import Weights

namespace Sparse.Stage
open Sparse.Pack Sparse.Elim Sparse.Cut
variable {ι η α : Type} {n : Nat} {free : ι → Prop}

def singlesOnly (u : View ι η n free) (rs : List (Guard ι)) :=
  rs.filter (lone u)

theorem loneMarks (u : View ι η n free) (rs : List (Guard ι)) :
    charge (Stage.hidden u) (singlesOnly u rs) = (singlesOnly u rs).length := by
  unfold singlesOnly charge targets
  induction rs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.filter_cons]
    cases v : lone u g with
    | false => exact ih
    | true =>
      have h := (Bool.and_eq_true _ _).mp v
      cases k : g.target with
      | none => simp [k] at h
      | some i =>
        have hi : Stage.hidden u i = 1 := by
          cases a : u.label i with
          | inl j => simp [k,isHidden,a] at h
          | inr j => simp [Stage.hidden,a]
        simp [k,hi,ih,Nat.add_comm]

open Sparse.Cascade

structure Detail (u : View ι η n free) (gs hs : List (Guard ι))
    (vs : List (Write ι)) (req : ι → Nat) (i : ι) (row : Entry) : Prop where
  legal : Legal row
  leaves : row.slots.leaves = consumers id (atLabel (Stage.hidden u) i) hs
  targets : row.slots.targets = charge (atLabel (Stage.hidden u) i) hs
  lone : row.slots.lone = charge (atLabel (Stage.hidden u) i) (singlesOnly u hs)
  spent : row.slots.spent = consumers Prod.snd (atLabel (Stage.hidden u) i) vs
  spentTarget : row.slots.spentTarget = charge (atLabel (Stage.hidden u) i) vs
  privateBalance : row.refund + gross id (atLabel req i) hs + gross Prod.snd (atLabel req i) vs =
    gross id (atLabel req i) gs

theorem totals (l : Universe ι) (u : View ι η n free)
    (gs hs : List (Guard ι)) (vs : List (Write ι))
    (req : ι → Nat) (row : ι → Entry)
    (initial : ∀ g ∈ gs, Valid id g) (last : ∀ g ∈ hs, Valid id g)
    (writes : ∀ w ∈ vs, Valid Prod.snd w)
    (detail : ∀ i, Detail u gs hs vs req i (row i)) :
    let xs := l.elems.map row
    (∀ x ∈ xs, Legal x) ∧
    Cascade.sum xs Cascade.leaves = consumers id (Stage.hidden u) hs ∧
    Cascade.sum xs Cascade.targets = charge (Stage.hidden u) hs ∧
    Cascade.sum xs Cascade.lone = (hs.filter (Stage.lone u)).length ∧
    Cascade.sum xs Cascade.spent = 40*consumers Prod.snd (Stage.hidden u) vs +
      6*charge (Stage.hidden u) vs ∧
    Cascade.sum xs Entry.refund + gross id req hs + gross Prod.snd req vs = gross id req gs := by
  dsimp only
  simp only [List.forall_mem_map,Cascade.sum,List.map_map,Function.comp_def,Cascade.leaves,
    Cascade.targets,Cascade.lone,Cascade.spent,(detail _).leaves,(detail _).targets,
    (detail _).lone,(detail _).spent,(detail _).spentTarget]
  refine ⟨fun i _ => (detail i).legal,diagonalConsumers l _ _ _ last,
    diagonalMarks l _ _,(diagonalMarks l _ _).trans (loneMarks u hs),?_,?_⟩
  · have z := add l.elems (fun i => 40*consumers Prod.snd (atLabel (Stage.hidden u) i) vs)
      (fun i => 6*charge (atLabel (Stage.hidden u) i) vs)
    rw [scale,scale,diagonalConsumers l _ _ _ writes,diagonalMarks] at z
    exact z
  · have h := congrArg (sum l.elems) (funext fun i => (detail i).privateBalance)
    rw [add,add,diagonalGross l _ _ _ last,diagonalGross l _ _ _ writes,
      diagonalGross l _ _ _ initial] at h
    exact h

end Sparse.Stage
#print axioms Sparse.Stage.loneMarks
#print axioms Sparse.Stage.totals
