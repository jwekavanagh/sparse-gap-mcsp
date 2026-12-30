import FromChain

namespace Sparse.Stage
open Sparse.Cut Sparse.Elim
variable {ι : Type} {p : ι → Bool} {gs : List (Guard ι)} {ws : List (Write ι)}

def requested (a : ι → Nat) (zs : List (Write ι)) :=
  ((zs.map Mark.item).map (fun z => a z.1)).sum
def usedBy (h : ι → Nat) (zs : List (Write ι)) :=
  ((zs.map Mark.item).map (fun z => weight h z.2)).sum
def selected (p : ι → Bool) (a : ι → Nat) (i : ι) := if p i then a i else 0

theorem affordable (a h : ι → Nat) (zs : List (Write ι))
    (b : ∀ z ∈ zs, a z.item.1 ≤ weight h z.item.2) :
    requested a zs ≤ usedBy h zs := by
  unfold requested usedBy
  induction zs with
  | nil => exact Nat.le_refl _
  | cons z zs ih =>
    rw [List.forall_mem_cons] at b
    exact Nat.add_le_add b.1 (ih b.2)

theorem blockBill (p : ι → Bool) (r : Guard ι) (zs : List (Write ι))
    (a : ι → Nat) (eq : zs.map Mark.item = writes (separate p r.item)) :
    requested a zs = weight (selected p a) r.item := by
  have k := (accounting p [r.item] a).1
  unfold requested
  rw [eq]
  unfold selected
  simpa only [predictions,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_map,Function.comp_def,bill,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero] using k

theorem blockRefund (p : ι → Bool) (r : Guard ι) (zs : List (Write ι))
    (a h : ι → Nat) (eq : zs.map Mark.item = writes (separate p r.item))
    (mark : ∀ i, r.target = some i → p i = true → targets zs = [])
    (v : Valid id r) (u : ∀ z ∈ zs, Valid Prod.snd z)
    (b : ∀ z ∈ zs, a z.item.1 ≤ weight h z.item.2) :
    6*requested a zs + 34*charge (selected p a) [r] + 34*charge h zs ≤ 40*usedBy h zs := by
  have k := affordable a h zs b
  have e : consumers Prod.snd h zs + charge h zs = usedBy h zs := pay _ _ _ u
  by_cases t : charge (selected p a) [r] = 0
  · omega
  obtain ⟨i,l,f⟩ : ∃ i, r.target = some i ∧ p i = true := by
    cases g : r.target with
    | none => simp [charge,targets,g] at t
    | some i =>
      refine ⟨i,rfl,?_⟩
      cases c : p i with
      | true => rfl
      | false => simp [charge,targets,g,selected,c] at t
  have z : charge h zs = 0 := by simp [charge,mark i l f]
  have w : consumers id (selected p a) [r] + charge (selected p a) [r] =
      requested a zs := by
    rw [blockBill p r zs a eq]
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,id_eq]
      using pay id (selected p a) [r] (by simpa using v)
  omega

theorem refund (tr : Chunks p gs ws) (a h : ι → Nat)
    (v : ∀ g ∈ gs, Valid id g) (u : ∀ z ∈ ws, Valid Prod.snd z)
    (b : ∀ z ∈ ws, a z.item.1 ≤ weight h z.item.2) :
    6*requested a ws + 34*charge (selected p a) gs + 34*charge h ws ≤ 40*usedBy h ws := by
  induction tr with
  | nil => exact Nat.le_refl _
  | @cons r rs w ws eq mark _ ih =>
    rw [List.forall_mem_cons] at v
    rw [List.forall_mem_append] at u b
    have k := blockRefund p r w a h eq mark v.1 u.1 b.1
    specialize ih v.2 u.2 b.2
    rw [show r::rs = [r]++rs from rfl]
    simp only [charge,targets,List.filterMap_append,requested,usedBy,List.map_append,
      List.sum_append] at k ih ⊢
    omega

theorem spentTransfer {d : Nat} {rs : List (Guard ι)} {can : ι → Prop}
    (run : Run can p rs gs ws d) (a h : ι → Nat)
    (v : ∀ g ∈ rs, Valid id g)
    (b : ∀ z ∈ ws, a z.item.1 ≤ weight h z.item.2) :
    6*consumers id (selected p a) rs + 40*charge (selected p a) rs ≤
    40*consumers Prod.snd h ws + 6*charge h ws := by
  have k := refund run.2.2.2.2.2.2.1 a h v run.2.2.2.1 b
  have c : consumers Prod.snd h ws + charge h ws = usedBy h ws := pay _ _ _ run.2.2.2.1
  have e : consumers id (selected p a) rs + charge (selected p a) rs = requested a ws := by
    rw [pay _ _ _ v]
    unfold requested
    rw [run.2.1]
    have z := (accounting p (rs.map Mark.item) a).1
    rw [List.map_map] at z
    exact z.symm
  omega

end Sparse.Stage
#print axioms Sparse.Stage.affordable
#print axioms Sparse.Stage.blockBill
#print axioms Sparse.Stage.blockRefund
#print axioms Sparse.Stage.refund
#print axioms Sparse.Stage.spentTransfer
