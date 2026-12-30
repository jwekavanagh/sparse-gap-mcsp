import Threshold
import Extract

namespace Sparse.Extract
open Sparse.Affine Sparse.Cut Sparse.Pack Sparse.Elim Sparse.Groups
open scoped Classical
variable {m w : Nat} {ι α : Type}

noncomputable def wrong (x : ι → Bool) (r : ι × Expr ι) :=
  flag (x r.1 ≠ ev x r.2)

theorem mistake (p x : ι → Bool) (es : List (Expr ι)) (h : ok x es) :
    ((predictions p es).map (wrong x)).sum ≤ (pins p x es).length := by
  induction es with
  | nil => simp [predictions,pins,protect]
  | cons e es ih =>
    obtain ⟨u,v⟩ := (cons _ _ _).mp h
    have l := ih v
    have a := boundSingle p e
    have b := Sparse.budget (predictions p [e]) (wrong x) 1 (fun r _ => by
      unfold wrong flag; split <;> omega)
    have j : predictions p (e::es) = predictions p [e] ++ predictions p es := by
      simp [predictions]
    rw [j,List.map_append,List.sum_append]
    cases z : bad x (separate p e) with
    | true =>
      have g : pins p x (e::es) = leaves e ++ pins p x es := by simp [pins,protect,z]
      rw [g,List.length_append]
      unfold Sparse.total at b
      omega
    | false =>
      have g : pins p x (e::es) = pins p x es := by simp [pins,protect,z]
      have f := (exactOn p x [e] (by simp [ok,u]) (by
        intro i hi; simp at hi; subst i; simpa [bad] using z)).2
      have c : (predictions p [e]).map (wrong x) = (predictions p [e]).map (fun _ => 0) := by
        apply List.map_congr_left
        intro r hr
        simp [wrong,flag,f _ hr]
      rw [g,c,nilCost,Nat.zero_add]
      exact l

theorem allErrors (t : Tree m w) (d : Fin m) (x : Vec m) (z : Param t → Bool)
    (success : ok (state t x z) (forest t)) :
    ((rules t d).map (fun r => miss r x z)).sum ≤
      (pins (first t) (state t x z) (forest t)).length := by
  rw [rules,List.map_map]
  have eq : (guess t).map ((fun r => miss r x z) ∘ rule t d) =
      (guess t).map (wrong (state t x z)) := by
    apply List.map_congr_left
    intro r hr
    have k : state t x z r.1 = x (rule t d r).dst := by rw [← (belongs t d r hr).1];rfl
    rw [wrong,k]
    rfl
  rw [eq]
  exact mistake _ _ _ success

theorem meanErrors (t : Tree m w) (d : Fin m)
    (q : Law α) (x : α → Vec m) (z : α → Param t → Bool) (E : Nat)
    (success : ∀ a, ok (state t (x a) (z a)) (forest t))
    (cost : ∀ a, (pins (first t) (state t (x a) (z a)) (forest t)).length ≤ E) :
    ((rules t d).map (loss q x z)).sum ≤ mass q * E := by
  unfold loss
  rw [← sumLaw q _ (fun r a => miss r (x a) (z a)),← constM]
  exact q.mono _ _ (fun a => Nat.le_trans (allErrors t d _ _ (success a)) (cost a))

def parameters (t : Tree m w) : List (Param t) :=
  (List.finRange w).map Sum.inl ++ (roots t).map Sum.inr

theorem allRoots {γ} (t : Chain γ) (i : Wire t) : i ∈ roots t := by
  induction t with
  | out => nomatch i
  | letE a t ih =>
    rw [roots]
    change Option _ at i
    cases i with
    | none => simp
    | some i => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (ih i))

theorem complete (t : Tree m w) (i : Param t) : i ∈ parameters t := by
  cases i with
  | inl j => exact List.mem_append.mpr (.inl (List.mem_map_of_mem (List.mem_finRange j)))
  | inr j => exact List.mem_append.mpr (.inr (List.mem_map_of_mem (allRoots _ j)))

theorem usesBound (t : Tree m w) (d : Fin m) (j : Param t) :
    Groups.count use j (rules t d) + bill (dot (par t j)) (reduced (first t) (forest t)) =
      bill (dot (par t j)) (forest t) := by
  have h : (fun i => if first t i then 0 else dot (par t j) i) = dot (par t j) := by
    funext i
    by_cases e : i = par t j
    · subst i; cases j <;> rfl
    · simp [dot,e]
  have k := (accounting (first t) (forest t) (dot (par t j))).2
  rw [h,Nat.add_comm] at k
  rw [Groups.count,rules,List.map_map]
  exact k

end Sparse.Extract
#print axioms Sparse.Extract.mistake
#print axioms Sparse.Extract.allErrors
#print axioms Sparse.Extract.meanErrors
#print axioms Sparse.Extract.allRoots
#print axioms Sparse.Extract.complete
#print axioms Sparse.Extract.usesBound
