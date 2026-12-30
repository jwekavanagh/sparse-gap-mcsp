import Representatives

namespace Sparse.Select
open Sparse.Stage Sparse.Cut Sparse.Pack Sparse.Elim
open scoped Classical
variable {n w d : Nat} {t : Chain (Source n w)} {gs : List (Guard (Label t))}
    {ws : List (Write (Label t))}

def boundaries (t : Chain (Source n w)) :=
  (roots t).filter fun i => decide (degree t i = 1)

theorem boundaryCount (t : Chain (Source n w)) : (boundaries t).length = cuts t := by
  unfold boundaries
  rw [← (costSum t).2]
  generalize roots t = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : degree t i = 1 <;> simp [h,ih,Nat.add_comm]

def owner (v : Write (Label t)) := v.item.1

theorem original (r : Run (variableSite t) (first t) (indexed t) gs ws d) :
    ws.map Mark.item = guess t ∧ ws.length = (once t).length ∧
    (ws.map owner).Nodup := by
  have e : ws.map Mark.item = guess t := by rw [r.2.1,(indexValid t).1]; rfl
  refine ⟨e,?_,?_⟩
  · simpa using (congrArg List.length e).trans (Extract.sizeGuess t)
  have h := Cut.distinct t
  rw [← e,List.map_map] at h
  exact h

noncomputable def unchosen (t : Chain (Source n w)) (seen : List (Fin n)) (v : Write (Label t)) :=
  decide (owner v ∉ seen.map (Extract.raw t))

noncomputable def clean (t : Chain (Source n w)) (v : Write (Label t)) :=
  decide (∀ i ∈ boundaries t, Sum.inr i ∉ leaves v.item.2)

theorem screen (r : Run (variableSite t) (first t) (indexed t) gs ws d)
    (seen : List (Fin n)) :
    ∃ xs : List (Write (Label t)), xs.Sublist ws ∧
      (once t).length ≤ seen.length + xs.length + 2*cuts t ∧
      ∀ v ∈ xs, unchosen t seen v = true ∧ clean t v = true := by
  let s := ws.filter (unchosen t seen)
  let xs := s.filter (clean t)
  let old := ws.filter fun v => !(unchosen t seen v)
  let lost := s.filter fun v => !(clean t v)
  obtain ⟨_,eq,nd⟩ := original r
  have a : old.length ≤ seen.length := by
    have k : (old.map owner).Nodup := nd.sublist ((List.filter_sublist).map _)
    have sub : old.map owner ⊆ seen.map (Extract.raw t) := by
      intro i hi
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
      simpa [unchosen] using (List.mem_filter.mp hv).2
    simpa using k.length_le_of_subset sub
  have b : lost.length ≤ 2*cuts t := by
    rw [Nat.mul_comm,← boundaryCount]
    apply coverBy lost (boundaries t) (fun i => hits (.inr i)) 2
    · intro v hv
      apply Classical.byContradiction
      intro no
      have h : clean t v = true := by
        apply decide_eq_true
        exact fun i hi g => no ⟨i,hi,Extract.used _ _ g⟩
      have e := (List.mem_filter.mp hv).2
      simp [h] at e
    intro i hi
    have k : degree t i = 1 := of_decide_eq_true (List.mem_filter.mp hi).2
    have sub : lost.Sublist ws := (List.filter_sublist).trans (List.filter_sublist)
    exact Nat.le_trans (Sparse.Split.costSub _ _ _ sub)
      (Nat.le_trans (gateLoad r i) (by omega))
  have u : s.length + old.length = ws.length := Sparse.partition _ _
  have g : xs.length + lost.length = s.length := Sparse.partition _ _
  refine ⟨xs,(List.filter_sublist).trans (List.filter_sublist),by omega,?_⟩
  intro v hv
  obtain ⟨h,j⟩ := List.mem_filter.mp hv
  exact ⟨(List.mem_filter.mp h).2,j⟩

end Sparse.Select
#print axioms Sparse.Select.boundaryCount
#print axioms Sparse.Select.original
#print axioms Sparse.Select.screen
