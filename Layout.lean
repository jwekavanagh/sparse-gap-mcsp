import PricedBound

namespace Sparse.Stage
open Sparse.Elim Sparse.Pack Sparse.Cut
open scoped Classical
variable {ι : Type} {n w d k : Nat} {t : Chain (Source n w)}
    {gs hs : List (Guard (Label t))} {ws vs : List (Write (Label t))}
    {pool rest : List (Label t)} {free : Label t → Prop}

theorem stillFree {can free : ι → Prop} {pool rest : List ι} {gs hs : List (Guard ι)}
    {vs : List (Write ι)} (s : Sweep d k can pool gs free rest hs vs)
    {i : ι} (h : can i) (out : i ∉ pool) : free i := by
  induction s with
  | stop => exact h
  | step _ _ ih =>
    apply ih ⟨h,by simp [singles,out]⟩
    exact fun b => out (List.mem_filter.mp b).1

/-- Each coordinate retains its raw input or represents a distinct gate. -/
structure Layout (t : Chain (Source n w)) (ws : List (Write (Label t))) where
  site : Fin n → Label t
  inj : ∀ i j, site i = site j → i = j
  spec : ∀ i, site i = .inl (.inl i) ∨
    (reads t i = 1 ∧ ∃ j, site i = .inr j ∧ 2 ≤ degree t j ∧ degree t j ≤ 8 ∧
      1 ≤ consumers Prod.snd (atom (.inr j)) ws + charge (atom (.inr j)) ws)

namespace Layout

variable (a : Layout t ws)

noncomputable def lookup (j : Label t) : Fin n ⊕ Label t :=
  if h : ∃ i, a.site i = j then .inl (Classical.choose h) else .inr j

theorem hit (i : Fin n) : a.lookup (a.site i) = .inl i := by
  unfold lookup
  split
  · rename_i h
    exact congrArg Sum.inl (a.inj _ _ (Classical.choose_spec h))
  · rename_i h
    exact False.elim (h ⟨i,rfl⟩)

theorem inv {j : Label t} {i : Fin n} (h : a.lookup j = .inl i) : j = a.site i := by
  unfold lookup at h
  split at h
  · rename_i b
    rw [← Sum.inl.inj h]
    exact (Classical.choose_spec b).symm
  contradiction

noncomputable def ordinary (gs : List (Guard (Label t))) (i : Fin n) :=
  if a.site i = .inl (.inl i) then decide (reads t i = 2)
  else decide (countAt gs (a.site i) ≤ 2)

theorem freeSite (s : Sweep d k (remain (variableSite t) (first t)) pool gs free rest hs vs)
    (out : ∀ i, a.site i ∉ pool) (i : Fin n) (h : a.ordinary gs i = true) : free (a.site i) := by
  apply stillFree s _ (out i)
  rcases a.spec i with b|⟨_,j,b,_⟩
  · simp [ordinary,b] at h
    simp [remain,variableSite,first,b,h]
  simp [remain,variableSite,first,b]

noncomputable def view (s : Sweep d k (remain (variableSite t) (first t)) pool gs free rest hs vs)
    (out : ∀ i, a.site i ∉ pool) : View (Label t) (Label t) n free where
  ord := a.ordinary gs
  label := a.lookup
  repr := a.site
  right := fun i _ => a.hit i
  legal := by
    intro j i b h
    rw [a.inv b]
    exact a.freeSite s out i h

theorem restore (s : Sweep d k (remain (variableSite t) (first t)) pool gs free rest hs vs)
    (out : ∀ i, a.site i ∉ pool) (x : Label t → Bool) :
    state (a.view s out) (fun i => x (a.site i)) x = x := by
  funext j
  by_cases h : ∃ i, a.site i = j
  · obtain ⟨i,rfl⟩ := h
    simp [state,view,hit]
  simp [state,view,lookup,h]

end Layout
end Sparse.Stage
#print axioms Sparse.Stage.stillFree
#print axioms Sparse.Stage.Layout.hit
#print axioms Sparse.Stage.Layout.inv
#print axioms Sparse.Stage.Layout.freeSite
#print axioms Sparse.Stage.Layout.restore
