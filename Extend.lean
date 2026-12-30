import LayoutBound

namespace Sparse.Stage.Layout
open scoped Classical
open Sparse.Elim Sparse.Pack Sparse.Cut Sparse.Affine
variable {n w H : Nat} {t : Chain (Source n w)} {ws : List (Write (Label t))}

def start (t : Chain (Source n w)) (ws : List (Write (Label t))) : Layout t ws where
  site := fun i => .inl (.inl i)
  inj := fun _ _ h => Sum.inl.inj (Sum.inl.inj h)
  spec := fun _ => .inl rfl

structure Batch (a : Layout t ws) (H : Nat) where
  promo : Name.Promotion n H
  next : Fin n → Label t
  unique : ∀ i ∈ promo.keys, ∀ j ∈ promo.keys, next i = next j → i = j
  fresh : ∀ i ∈ promo.keys, ∀ j, a.site j ≠ next i
  target : ∀ i ∈ promo.keys, a.site i = .inl (.inl i) ∧ reads t i = 1
  gate : ∀ i ∈ promo.keys, ∃ j, next i = .inr j ∧ 2 ≤ degree t j ∧ degree t j ≤ 8 ∧
      1 ≤ consumers Prod.snd (atom (.inr j)) ws + charge (atom (.inr j)) ws

variable {a : Layout t ws}

def extend (b : Batch a H) : Layout t ws where
  site := fun i => if i ∈ b.promo.keys then b.next i else a.site i
  inj := by
    intro i j h
    split at h <;> split at h
    · exact b.unique _ (by assumption) _ (by assumption) h
    · exact False.elim (b.fresh _ (by assumption) _ h.symm)
    · exact False.elim (b.fresh _ (by assumption) _ h)
    exact a.inj _ _ h
  spec := by
    intro i
    by_cases h : i ∈ b.promo.keys
    · simp only [h,↓reduceIte]
      exact .inr ⟨(b.target i h).2,b.gate i h⟩
    simpa only [h,↓reduceIte] using a.spec i

theorem overwrite (b : Batch a H) (x : Label t → Bool) :
    Name.overwrite b.promo (fun i => x (a.site i)) (fun i => x (b.next i)) =
      fun i => x ((extend b).site i) := by
  funext i
  by_cases h : i ∈ b.promo.keys <;> simp [Name.overwrite,extend,h]

def accurate (a : Layout t ws) (seen : List (Fin n)) :=
  ∀ i, i ∈ seen ↔ a.site i ≠ .inl (.inl i)

theorem updated (b : Batch a H) {seen : List (Fin n)} (v : accurate a seen) :
    accurate (extend b) (b.promo.keys++seen) := by
  intro i
  rw [List.mem_append,v]
  by_cases h : i ∈ b.promo.keys
  · obtain ⟨j,e,_⟩ := b.gate i h
    simp [extend,h,e]
  simp [extend,h]

theorem wasOnce {seen : List (Fin n)} (v : accurate a seen) :
    ∀ i ∈ seen, reads t i = 1 := by
  intro i h
  exact ((a.spec i).resolve_left ((v i).mp h)).1

theorem selected {seen : List (Fin n)} (v : accurate a seen) (nd : seen.Nodup) :
    ((List.finRange n).filter (fun i => decide (reads t i = 1 ∧ a.site i ≠ .inl (.inl i)))).length =
      seen.length := by
  apply Nat.le_antisymm
  · apply List.Nodup.length_le_of_subset ((List.nodup_finRange n).filter _)
    intro i h
    exact (v i).mpr (of_decide_eq_true (List.mem_filter.mp h).2).2
  apply List.Nodup.length_le_of_subset nd
  intro i h
  exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ⟨wasOnce v i h,(v i).mp h⟩⟩

end Sparse.Stage.Layout
#print axioms Sparse.Stage.Layout.overwrite
#print axioms Sparse.Stage.Layout.updated
#print axioms Sparse.Stage.Layout.wasOnce
#print axioms Sparse.Stage.Layout.selected
