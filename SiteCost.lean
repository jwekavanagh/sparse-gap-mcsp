import Layout

namespace Sparse.Stage.Layout
open Sparse.Elim Sparse.Pack Sparse.Cut
open scoped Classical
variable {n w d k : Nat} {t : Chain (Source n w)}
    {gs hs : List (Guard (Label t))} {ws vs : List (Write (Label t))}
    {pool rest : List (Label t)} {free : Label t → Prop}
    (a : Layout t ws)
    (s : Sweep d k (remain (variableSite t) (first t)) pool gs free rest hs vs)
    (out : ∀ i, a.site i ∉ pool)

theorem pointEq (i : Fin n) : Stage.point (a.view s out) i = atom (a.site i) := by
  funext j
  by_cases e : j = a.site i
  · subst j; simp [Stage.point,view,hit,atom]
  have ne : a.lookup j ≠ .inl i := fun h => e (a.inv h)
  unfold Stage.point
  change Sum.elim _ _ (a.lookup j) = _
  cases b : a.lookup j <;> simp [b] at ne <;> simp [atom,e,ne]

theorem rawCost (r : Run (variableSite t) (first t) (indexed t) gs ws d) (i : Fin n) :
    countAt gs (.inl (.inl i)) ≤ reads t i := by
  have m := noGrowth (first t) ((indexed t).map Mark.item) (atom (.inl (.inl i)))
  rw [← r.1,(indexValid t).1] at m
  have z : atom (Sum.inl (β:=Wire t) (Sum.inl (β:=Fin w ⊕ Bool) i)) =
      Sum.elim (spike i) (fun _ => 0) := by
    funext j
    rcases j with (j|j)|j
    · by_cases b : i = j
      · subst j; simp [atom,spike]
      simp [atom,spike,b,Ne.symm b]
    · simp [atom,spike]
    · simp [atom]
  unfold countAt
  rw [z,← rawBill]
  rw [z] at m
  exact m

theorem two (r : Run (variableSite t) (first t) (indexed t) gs ws d)
    (i : Fin n) (h : (a.view s out).ord i = true) :
    bill (Stage.point (a.view s out) i) (gs.map Mark.item) ≤ 2 := by
  rw [pointEq]
  change countAt gs (a.site i) ≤ 2
  change a.ordinary gs i = true at h
  unfold ordinary at h
  split at h
  · rename_i b
    rw [b,← of_decide_eq_true h]
    exact rawCost r i
  exact of_decide_eq_true h

theorem incidence (r : Run (variableSite t) (first t) (indexed t) gs ws d)
    (i : Fin n) (edit : reads t i = 1) :
    bill (Stage.point (a.view s out) i) (gs.map Mark.item) ≤ 8 := by
  rw [pointEq]
  change countAt gs (a.site i) ≤ 8
  rcases a.spec i with b|⟨_,j,b,_,low,used⟩
  · rw [b]
    have := rawCost r i
    omega
  rw [b]
  have h : consumers id (atom (.inr j)) gs + charge (atom (.inr j)) gs = countAt gs (.inr j) :=
    pay _ _ _ r.2.2.1
  obtain ⟨x,y⟩ := gateSplit r j
  omega

end Sparse.Stage.Layout
#print axioms Sparse.Stage.Layout.pointEq
#print axioms Sparse.Stage.Layout.rawCost
#print axioms Sparse.Stage.Layout.two
#print axioms Sparse.Stage.Layout.incidence
