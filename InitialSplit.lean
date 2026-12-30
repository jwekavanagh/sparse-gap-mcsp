import Rows

namespace Sparse.Stage
open Sparse.Elim Sparse.Pack Sparse.Cut
variable {n w d : Nat} {t : Chain (Source n w)}
    {gs : List (Guard (Label t))} {ws : List (Write (Label t))}

theorem indexedCharge (t : Chain (Source n w)) (f : Label t → Nat) :
    charge f (indexed t) = ((roots t).map (fun i => f (.inr i))).sum := by
  rw [← rootWeights t Sum.inl Sum.inr f]
  change _ = rootBill f (system t)
  unfold indexed charge targets rootBill
  generalize system t = cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases e : c.target <;> simp [e,push] at ih ⊢ <;> exact ih

theorem gateSplit (r : Run (variableSite t) (first t) (indexed t) gs ws d)
    (i : Wire t) :
    charge (atom (.inr i)) gs + charge (atom (.inr i)) ws = 1 ∧
    consumers id (atom (.inr i)) gs + consumers Prod.snd (atom (.inr i)) ws = degree t i := by
  have c : charge (atom (.inr i)) (indexed t) = 1 := by
    rw [indexedCharge]
    apply Extract.dotSum _ (Extract.rootsND t) i (Extract.allRoots t i) (fun _ => 1)
    · simp [atom]
    · intro j hj; simp [atom,hj]
  obtain ⟨a,b⟩ := runAt r (.inr i)
  have k : consumers id (atom (.inr i)) (indexed t) + charge (atom (.inr i)) (indexed t) =
      bill (atom (.inr i)) ((indexed t).map Mark.item) := pay _ _ _ (indexValid t).2
  rw [(indexValid t).1,c,show atom (Sum.inr (α:=Source n w) i) = Extract.dot (.inr i) from rfl,
    Extract.rootCount] at k
  change consumers id (atom (.inr i)) (indexed t) + 1 = degree t i + 1 at k
  simp only [first,Bool.false_eq_true,↓reduceIte] at a b
  exact ⟨a.trans c,by omega⟩

theorem inputSplit (r : Run (variableSite t) (first t) (indexed t) gs ws d)
    (i : Source n w) (e : onlyRaw i = 0) :
    charge (atom (.inl i)) gs + charge (atom (.inl i)) ws = 0 ∧
    consumers id (atom (.inl i)) gs + consumers Prod.snd (atom (.inl i)) ws =
      income t (.inl i) := by
  have c : charge (atom (.inl i)) (indexed t) = 0 := by
    rw [indexedCharge]
    simp [atom,nilCost]
  have f : first t (.inl i) = false := by cases i <;> simp [first,onlyRaw] at *
  obtain ⟨a,b⟩ := runAt r (.inl i)
  have k : consumers id (atom (.inl i)) (indexed t) + charge (atom (.inl i)) (indexed t) =
      bill (atom (.inl i)) ((indexed t).map Mark.item) := pay _ _ _ (indexValid t).2
  have v : (fun j : Source n w => atom (Sum.inl (β:=Wire t) i) (.inl j)) =
      atLabel (fun j => 1-onlyRaw j) i := by
    rw [atomOne (i:=i) (f:=fun j => 1-onlyRaw j) (show (fun j => 1-onlyRaw j) i = 1 by simp [e])]
    funext j; simp [atom]
  rw [(indexValid t).1,Cut.total,v] at k
  simp [atom,nilCost,c] at k
  simp [f,c,k,income] at a b ⊢
  exact ⟨a,b⟩

end Sparse.Stage
#print axioms Sparse.Stage.indexedCharge
#print axioms Sparse.Stage.gateSplit
#print axioms Sparse.Stage.inputSplit
