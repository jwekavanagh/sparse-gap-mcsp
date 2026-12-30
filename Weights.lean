import Conditional
import Fees

namespace Sparse.Stage
open Sparse.Pack Sparse.Elim Sparse.Cut
open scoped Classical
variable {ι α : Type}

/-- Exhaustive enumeration without multiplicity. -/
structure Universe (ι : Type) where
  elems : List ι
  distinct : elems.Nodup
  all : ∀ i, i ∈ elems

def sum (l : List ι) (f : ι → Nat) := (l.map f).sum

theorem add (l : List ι) (f g : ι → Nat) :
    sum l (fun i => f i + g i) = sum l f + sum l g := by
  unfold sum
  induction l <;> simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> omega

theorem scale (l : List ι) (k : Nat) (f : ι → Nat) :
    sum l (fun i => k*f i) = k*sum l f := by
  unfold sum
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

theorem swap (l : List ι) (m : List α) (f : ι → α → Nat) :
    sum l (fun i => sum m (f i)) = sum m (fun j => sum l (fun i => f i j)) := by
  induction l with
  | nil =>
    simp only [sum,List.map_nil,List.sum_nil,nilCost]
  | cons i l ih =>
    change sum m (f i) + sum l (fun a => sum m (f a)) =
      sum m (fun j => f i j + sum l (fun a => f a j))
    rw [add,ih]

noncomputable def atLabel (f : ι → Nat) (i j : ι) := if i = j then f i else 0

theorem diagonal (u : Universe ι) (f : ι → Nat) (j : ι) :
    sum u.elems (fun i => atLabel f i j) = f j := by
  apply Sparse.Extract.dotSum _ u.distinct j (u.all j) f
  · simp [atLabel]
  · intro i h;simp [atLabel,h]

theorem diagonalList (u : Universe ι) (f : ι → Nat) (l : List ι) :
    sum u.elems (fun i => sum l (atLabel f i)) = sum l f := by
  rw [swap]
  simp only [diagonal]

theorem diagonalWeight (u : Universe ι) (f : ι → Nat) (t : Expr ι) :
    sum u.elems (fun i => weight (atLabel f i) t) = weight f t := by
  simp only [← Sparse.Extract.leafWeight]
  exact diagonalList u f _

theorem diagonalMarks (u : Universe ι) (f : ι → Nat) (rs : List (Mark ι α)) :
    sum u.elems (fun i => charge (atLabel f i) rs) = charge f rs :=
  diagonalList u f _

theorem diagonalConsumers (u : Universe ι) (f : ι → Nat) (body : α → Expr ι)
    (rs : List (Mark ι α)) (v : ∀ r ∈ rs, Valid body r) :
    sum u.elems (fun i => consumers body (atLabel f i) rs) = consumers body f rs := by
  have a := diagonalMarks u f rs
  have b := pay body f rs v
  have k : sum u.elems (fun i => consumers body (atLabel f i) rs + charge (atLabel f i) rs) =
      ((rs.map Mark.item).map fun z => weight f (body z)).sum := by
    simp only [pay body _ rs v]
    have z := swap u.elems (rs.map Mark.item) (fun i z => weight (atLabel f i) (body z))
    simp only [diagonalWeight] at z
    exact z
  rw [add,a] at k
  omega

theorem diagonalGross (u : Universe ι) (f : ι → Nat) (body : α → Expr ι)
    (rs : List (Mark ι α)) (v : ∀ r ∈ rs, Valid body r) :
    sum u.elems (fun i => gross body (atLabel f i) rs) = gross body f rs := by
  simp only [grossPay body _ rs v]
  rw [add,scale,scale,diagonalConsumers u _ _ _ v,diagonalMarks]

end Sparse.Stage
#print axioms Sparse.Stage.add
#print axioms Sparse.Stage.scale
#print axioms Sparse.Stage.swap
#print axioms Sparse.Stage.diagonal
#print axioms Sparse.Stage.diagonalList
#print axioms Sparse.Stage.diagonalWeight
#print axioms Sparse.Stage.diagonalMarks
#print axioms Sparse.Stage.diagonalConsumers
#print axioms Sparse.Stage.diagonalGross
