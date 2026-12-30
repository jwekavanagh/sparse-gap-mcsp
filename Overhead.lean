import VisibleRows

namespace Sparse.Stage
open Sparse.Elim Sparse.Pack Sparse.Cut
open scoped Classical
variable {ι : Type} {n w d k M P E : Nat} {t : Chain (Source n w)}
    {gs hs : List (Guard (Label t))} {vs : List (Write (Label t))}
    {pool rest : List (Label t)} {free can : Label t → Prop}

def artificial (t : Chain (Source n w)) : Label t → Nat
  | .inl _ => 0
  | .inr i => if degree t i = 1 then 1 else 0

theorem artificialTotal (t : Chain (Source n w)) :
    sum (labels t).elems (artificial t) = cuts t := by
  simp [sum,labels,mergeUniverse,List.sum_append,Function.comp_def,artificial,nilCost,(costSum t).2]

theorem sumMono (l : List ι) (f g : ι → Nat) (h : ∀ i, f i ≤ g i) :
    sum l f ≤ sum l g := by
  induction l with
  | nil => exact .refl
  | cons i l ih => exact Nat.add_le_add (h i) ih

theorem smallSet (l r : List ι) (nd : l.Nodup) (p : ι → Bool) :
    sum l (fun i => if i ∈ r ∧ p i = true then 1 else 0) ≤ (r.filter p).length := by
  let q := fun i => decide (i ∈ r ∧ p i = true)
  have h : (l.filter q).length ≤ (r.filter p).length := by
    apply List.Nodup.length_le_of_subset (nd.filter _)
    intro i hi
    exact List.mem_filter.mpr (of_decide_eq_true (List.mem_filter.mp hi).2)
  apply Nat.le_trans _ h
  clear h nd
  induction l with
  | nil => exact .refl
  | cons i l ih =>
    rw [List.filter_cons]
    change (if i ∈ r ∧ p i = true then 1 else 0) + sum l _ ≤ _
    by_cases u : i ∈ r ∧ p i = true
    · rw [ite_eq_left u,ite_eq_left (show q i = true from decide_eq_true u),List.length_cons]
      omega
    rw [ite_eq_right u,ite_eq_right (show q i ≠ true from fun b => u (of_decide_eq_true b))]
    omega

noncomputable def overhead (t : Chain (Source n w)) (rest : List (Label t))
    (hs : List (Guard (Label t))) (i : Label t) :=
  52*artificial t i + 66*(if i ∈ rest ∧ countAt hs i ≤ 1 then 1 else 0)

theorem extraTotal {x : Label t → Bool} (s : Sweep d k can pool gs free rest hs vs)
    (nd : pool.Nodup) (eligible : ∀ i ∈ pool, can i) (h : Ensemble free hs x M P E)
    (row : Label t → Cascade.Entry) (cap : ∀ i, (row i).extra ≤ overhead t rest hs i) :
    Cascade.sum ((labels t).elems.map row) Cascade.Entry.extra ≤
      52*cuts t + 66*(M+P+waiting rest hs) := by
  simp only [Cascade.sum,List.map_map,Function.comp_def]
  apply Nat.le_trans (sumMono _ _ _ cap)
  unfold overhead
  rw [add,scale,scale,artificialTotal]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply Nat.le_trans _ (exceptions s nd eligible h)
  have z := smallSet _ rest (labels t).distinct (fun i => decide (countAt hs i ≤ 1))
  simpa only [decide_eq_true_eq] using z

end Sparse.Stage
#print axioms Sparse.Stage.artificialTotal
#print axioms Sparse.Stage.sumMono
#print axioms Sparse.Stage.smallSet
#print axioms Sparse.Stage.extraTotal
