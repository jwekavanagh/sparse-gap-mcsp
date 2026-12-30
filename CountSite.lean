import SiteCost

namespace Sparse.Stage.Layout
open Sparse.Elim Sparse.Pack Sparse.Cut
open scoped Classical
variable {n w d k : Nat} {t : Chain (Source n w)}
    {gs hs : List (Guard (Label t))} {ws vs : List (Write (Label t))}
    {pool rest : List (Label t)} {free : Label t → Prop}
    (a : Layout t ws)
    (s : Sweep d k (remain (variableSite t) (first t)) pool gs free rest hs vs)
    (out : ∀ i, a.site i ∉ pool)

theorem pullback (f : Label t → Nat) (zero : ∀ j, (∀ i, a.site i ≠ j) → f j = 0) :
    sum (labels t).elems f = sum (List.finRange n) (fun i => f (a.site i)) := by
  have eq (j : Label t) : sum (List.finRange n) (fun i => atLabel f j (a.site i)) = f j := by
    by_cases h : ∃ i, a.site i = j
    · obtain ⟨i,rfl⟩ := h
      apply Extract.dotSum _ (List.nodup_finRange n) i (List.mem_finRange i) (fun i => f (a.site i))
      · simp [atLabel]
      · intro l ne
        have b : a.site i ≠ a.site l := fun x => ne (a.inj i l x).symm
        simp [atLabel,b]
    have z := zero j (fun i e => h ⟨i,e⟩)
    simp [sum,atLabel,z,nilCost]
  have q := swap (labels t).elems (List.finRange n) (fun j i => atLabel f j (a.site i))
  simp only [eq,diagonal] at q
  exact q

theorem noName (j : Label t) (ne : ∀ i, a.site i ≠ j) : nameCount t (a.view s out) j = 0 := by
  have h : ¬∃ i, a.site i = j := fun ⟨i,e⟩ => ne i e
  cases j <;> simp [nameCount,hidden,view,lookup,h]

theorem counted :
    sum (labels t).elems (nameCount t (a.view s out)) =
      ((List.finRange n).filter (fun i => decide (reads t i = 1 ∧ a.site i ≠ .inl (.inl i)))).length ∧
    (Pack.twice t).length + sum (labels t).elems (lowName t (a.view s out) gs) =
      ((List.finRange n).filter (a.view s out).ord).length := by
  rw [a.pullback _ (a.noName s out),a.pullback _ (by
    intro j h
    simp [lowName,a.noName s out j h])]
  unfold Pack.twice
  generalize List.finRange n = l
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    simp only [List.filter_cons,sum,List.map_cons,List.sum_cons] at ih ⊢
    simp [lowName,nameCount] at ih
    have z : hidden (a.view s out) (a.site i) = 0 := by simp [hidden,view,hit]
    rcases a.spec i with b|⟨e,j,b,_⟩
    · cases h : decide (reads t i = 2) <;>
        simp only [show (a.view s out).ord i = decide (reads t i = 2) by simp [view,ordinary,b],
          h,b,lowName,nameCount] <;> simp <;> omega
    · rw [b] at z
      have q : (a.view s out).ord i = decide (countAt gs (.inr j) ≤ 2) := by simp [view,ordinary,b]
      by_cases g : countAt gs (.inr j) ≤ 2 <;>
        simp [q,g,b,lowName,nameCount,z,e] <;> omega

end Sparse.Stage.Layout
#print axioms Sparse.Stage.Layout.pullback
#print axioms Sparse.Stage.Layout.noName
#print axioms Sparse.Stage.Layout.counted
