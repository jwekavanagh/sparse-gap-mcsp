import Classified

namespace Sparse.Stage
open Sparse.Elim Sparse.Pack Sparse.Cut Sparse.Cascade
variable {n w d k : Nat} {η : Type} {t : Chain (Source n w)}
    {gs hs : List (Guard (Label t))} {ws vs : List (Write (Label t))}
    {pool rest : List (Label t)} {free : Label t → Prop}
    {req : Label t → Nat}

theorem rawAccount (r : Run (variableSite t) (first t) (indexed t) gs ws d)
    (s : Sweep d k (remain (variableSite t) (first t)) pool gs free rest hs vs)
    (u : View (Label t) η n free) (i : Fin n) (zero : req (.inl (.inl i)) = 0)
    (edit : hidden u (.inl (.inl i)) = 1 → reads t i = 1) :
    Detail u gs hs vs req (.inl (.inl i)) ⟨empty,0,0,0,0,0,0,0,0⟩ ∧
    income t (.inl (.inl i)) = 0 := by
  constructor
  · by_cases hid : hidden u (.inl (.inl i)) = 1
    · obtain ⟨a,h,_⟩ := account u s r.2.2.1 (.inl (.inl i)) hid
      obtain ⟨b,c⟩ := runAt r (.inl (.inl i))
      simp [first,edit hid] at b c
      have y := h.bound
      have g := h.usesEq
      have j := h.rootsEq
      have e : a = empty := by
        cases a
        simp only [uses,Cascade.roots,empty] at y g j ⊢
        congr <;> omega
      exact h.detail req _ e.symm .silent (.inl ⟨zero,rfl⟩)
    have e : hidden u (.inl (.inl i)) = 0 := by
      unfold hidden at *
      cases b : u.label (.inl (.inl i)) <;> simp [b] at hid ⊢
    exact shownDetail e zero _ .silent rfl rfl
  · simp only [income]
    rw [atomZero (i:=Sum.inl i) (f:=fun j : Source n w => 1-onlyRaw j) rfl,zeroLoad]

theorem nameAccount (u : View (Label t) η n free) (i : Wire t)
    (zero : req (.inr i) = 0) (visible : hidden u (.inr i) = 0)
    (fan : 2 ≤ degree t i) (high : 2 < countAt gs (.inr i) → 3 ≤ degree t i) :
    ∃ row, Detail u gs hs vs req (.inr i) row ∧ row.supply = income t (.inr i) ∧
      row.ordinary = (if countAt gs (.inr i) ≤ 2 then 1 else 0) ∧
      row.ordinary + row.visible = 1 ∧ row.extra = 0 := by
  split
  · exact ⟨_,shownDetail visible zero _ (.low _ fan) rfl rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨_,shownDetail visible zero _ (.high _ (high (by omega))) rfl rfl,rfl,rfl,rfl,rfl⟩

theorem highName (r : Run (variableSite t) (first t) (indexed t) gs ws d)
    (i : Wire t) (used : 1 ≤ consumers Prod.snd (atom (.inr i)) ws + charge (atom (.inr i)) ws)
    (high : 2 < countAt gs (.inr i)) : 3 ≤ degree t i := by
  obtain ⟨a,b⟩ := gateSplit r i
  have z : consumers id (atom (.inr i)) gs + charge (atom (.inr i)) gs = countAt gs (.inr i) :=
    pay _ _ _ r.2.2.1
  omega

end Sparse.Stage
#print axioms Sparse.Stage.rawAccount
#print axioms Sparse.Stage.nameAccount
#print axioms Sparse.Stage.highName
