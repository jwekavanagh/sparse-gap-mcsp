import SweepBound

namespace Sparse.Stage
open Sparse.Pack Sparse.Elim Sparse.Cut
variable {ι α : Type} {d k : Nat} {gs hs : List (Guard ι)} {vs : List (Write ι)}
    {can free : ι → Prop} {pool rest : List ι}

def gross (body : α → Expr ι) (a : ι → Nat) (rs : List (Mark ι α)) :=
  6*((rs.map Mark.item).map (fun x => weight a (body x))).sum + 34*charge a rs

theorem grossPay (body : α → Expr ι) (a : ι → Nat) (rs : List (Mark ι α))
    (v : ∀ r ∈ rs, Valid body r) :
    gross body a rs = 6*consumers body a rs + 40*charge a rs := by
  unfold gross
  rw [← pay body a rs v]
  omega

theorem grossSplit (p : ι → Bool) (a : ι → Nat) (rs : List (Guard ι)) :
    gross id a rs = gross id (selected p a) rs + gross id (fun i => if p i then 0 else a i) rs := by
  have f : a = fun i => selected p a i + (if p i then 0 else a i) := by
    funext i
    cases h : p i <;> simp [selected,h]
  have add (s : List ι) (u v : ι → Nat) :
      (s.map (fun i => u i+v i)).sum = (s.map u).sum + (s.map v).sum := by
    induction s with
    | nil => rfl
    | cons i s ih => simp only [List.map_cons,List.sum_cons,ih];omega
  have cost (s : List (Expr ι)) (u v : ι → Nat) :
      bill (fun i => u i+v i) s = bill u s + bill v s := by
    unfold bill
    induction s with
    | nil => rfl
    | cons i s ih => simp only [List.map_cons,List.sum_cons,weightAdd,ih];omega
  conv => lhs; rw [f]
  unfold gross charge
  simp only [id_eq]
  unfold bill at cost
  rw [cost,add,Nat.mul_add,Nat.mul_add 34,Nat.add_add_add_comm]
  <;> rfl

theorem stepRefund {p : ι → Bool} (r : Run can p gs hs vs d)
    (v : ∀ g ∈ gs, Valid id g) (a h : ι → Nat)
    (b : ∀ z ∈ vs, a z.item.1 ≤ weight h z.item.2) :
    gross id a gs + 34*charge h vs ≤
      gross id a hs + gross Prod.snd a vs + 40*usedBy h vs := by
  rw [grossSplit p a gs,grossPay _ _ _ v,grossPay _ _ _ v,
    grossPay _ _ _ r.2.2.1,grossPay _ _ _ r.2.2.2.1]
  obtain ⟨x,y⟩ := r.2.2.2.2.2.1 a
  have f := spentTransfer r a h v b
  have u : consumers Prod.snd h vs + charge h vs = usedBy h vs := pay _ _ _ r.2.2.2.1
  omega

theorem allRefund (s : Sweep d k can pool gs free rest hs vs)
    (v : ∀ g ∈ gs, Valid id g) (a h : ι → Nat)
    (b : ∀ z ∈ vs, a z.item.1 ≤ weight h z.item.2) :
    gross id a gs + 34*charge h vs ≤
      gross id a hs + gross Prod.snd a vs + 40*usedBy h vs := by
  induction s with
  | stop => simp [gross,charge,targets,usedBy]
  | @step can pool gs next ws n free rest hs vs r _ ih =>
    rw [List.forall_mem_append] at b
    have x := stepRefund r v a h b.1
    specialize ih r.2.2.1 b.2
    simp only [gross,usedBy,charge,targets,List.filterMap_append,List.map_append,List.sum_append]
      at ih x ⊢
    omega

theorem cumulative (s : Sweep d k can pool gs free rest hs vs)
    (v : ∀ g ∈ gs, Valid id g) (a h : ι → Nat)
    (b : ∀ z ∈ vs, a z.item.1 ≤ weight h z.item.2) :
    6*consumers id a gs + 40*charge a gs ≤
      6*consumers id a hs + 40*charge a hs +
      (6*consumers Prod.snd a vs + 40*charge a vs) +
      (40*consumers Prod.snd h vs + 6*charge h vs) := by
  obtain ⟨u,w,_⟩ := sweepShape s v
  have x := allRefund s v a h b
  rw [grossPay _ _ _ v,grossPay _ _ _ u,grossPay _ _ _ w] at x
  have y : consumers Prod.snd h vs + charge h vs = usedBy h vs := pay _ _ _ w
  omega

end Sparse.Stage
#print axioms Sparse.Stage.grossPay
#print axioms Sparse.Stage.grossSplit
#print axioms Sparse.Stage.stepRefund
#print axioms Sparse.Stage.allRefund
#print axioms Sparse.Stage.cumulative
