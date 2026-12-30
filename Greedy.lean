import Alternatives

namespace Sparse.Switch
open Sparse.Affine
variable {α β : Type}

theorem greedy (xs : List α) (r : α → α → Prop)
    (self : ∀ i, ¬r i i) :
    ∃ ys : List α, ys ⊆ xs ∧ ys.Pairwise r ∧ ∀ i ∈ xs, ∃ j ∈ ys, ¬r i j := by
  classical
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons i xs ih =>
    obtain ⟨ys,sub,pair,cover⟩ := ih
    by_cases h : ∀ j ∈ ys, r i j
    · refine ⟨i::ys,List.cons_subset_cons _ sub,List.pairwise_cons.mpr ⟨h,pair⟩,?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with e | e
      · subst k; exact ⟨i,by simp,self i⟩
      obtain ⟨j,u,w⟩ := cover k e
      exact ⟨j,List.mem_cons_of_mem _ u,w⟩
    · refine ⟨ys,fun _ m => List.mem_cons_of_mem _ (sub m),pair,?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with e | e
      · subst k
        obtain ⟨j,t⟩ := Classical.not_forall.mp h
        exact ⟨j,Classical.byContradiction fun n => t (fun a => False.elim (n a)),
          fun g => t (fun _ => g)⟩
      exact cover k e

theorem incidence (xs ys : List α) (r : α → α → Bool)
    (cover : ∀ i ∈ xs, ∃ j ∈ ys, r i j = true) :
    xs.length ≤ (ys.map fun j => (xs.filter fun i => r i j).length).sum := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    obtain ⟨j,hj,e⟩ := cover i (by simp)
    have t := ih (fun k hk => cover k (List.mem_cons_of_mem _ hk))
    have extra : ∀ zs : List α,
        (zs.map fun j => (xs.filter fun i => r i j).length).sum +
        (zs.filter (r i)).length =
        (zs.map fun j => ((i::xs).filter fun i => r i j).length).sum := by
      intro zs
      induction zs with
      | nil => rfl
      | cons z zs step =>
        cases b : r i z <;> simp [b] <;> omega
    rw [← extra,List.length_cons]
    have := List.length_pos_of_mem (List.mem_filter.mpr ⟨hj,e⟩)
    omega

theorem sumBound (s : List α) (f : α → Nat) (k : Nat) (b : ∀ i ∈ s, f i ≤ k) :
    (s.map f).sum ≤ s.length*k := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.forall_mem_cons] at b
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := ih b.2
    omega

theorem independent (xs : List α) (r : α → α → Bool) (d : Nat)
    (self : ∀ i, r i i = true)
    (degree : ∀ j ∈ xs, (xs.filter fun i => r i j).length ≤ d) :
    ∃ ys : List α, ys ⊆ xs ∧ ys.Pairwise (fun i j => r i j = false) ∧
      xs.length ≤ ys.length*d := by
  obtain ⟨ys,sub,pair,c⟩ := greedy xs (fun i j => r i j = false) (by simp [self])
  refine ⟨ys,sub,pair,Nat.le_trans (incidence xs ys r ?_)
    (sumBound _ _ d (fun j hj => degree j (sub hj)))⟩
  intro i hi
  obtain ⟨j,hj,h⟩ := c i hi
  exact ⟨j,hj,by simpa using h⟩

theorem expectation (p : Law β) (xs : List α) (hit : α → β → Bool) :
    p.M (fun b => (xs.filter fun i => hit i b).length) =
      (xs.map fun i => p.M (fun b => bit (hit i b))).sum := by
  induction xs with
  | nil => simp [constM]
  | cons i xs ih =>
    have eq : (fun b => ((i::xs).filter fun j => hit j b).length) =
        fun b => bit (hit i b) + (xs.filter fun j => hit j b).length := by
      funext b
      cases h : hit i b <;> simp [h,bit,Nat.add_comm]
    rw [eq,p.add,ih,List.map_cons,List.sum_cons]

/-- The probability scale q is a common denominator for a lower
bound on one local pattern. E is the total loss from edits and pins. -/
theorem transfer (p : Law β) (xs : List α) (hit : α → β → Bool)
    (r : α → α → Bool) (d q M E : Nat)
    (self : ∀ i, r i i = true)
    (degree : ∀ j ∈ xs, (xs.filter fun i => r i j).length ≤ d)
    (compare : ∀ ys : List α, ys ⊆ xs → ys.Pairwise (fun i j => r i j = false) →
      mass p * ys.length ≤ q * (ys.map fun i => p.M (fun b => bit (hit i b))).sum + E)
    (cap : ∀ ys : List α, ys ⊆ xs → ys.Pairwise (fun i j => r i j = false) →
      p.M (fun b => (ys.filter fun i => hit i b).length) ≤ mass p * M) :
    mass p * xs.length ≤ (q * (mass p * M) + E) * d := by
  obtain ⟨ys,sub,pair,b⟩ := independent xs r d self degree
  have c := cap ys sub pair
  rw [expectation] at c
  have h := Nat.le_trans (compare ys sub pair) (Nat.add_le_add_right (Nat.mul_le_mul_left q c) E)
  exact Nat.le_trans (Nat.mul_le_mul_left _ b) (by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right d h)

theorem extract {ι : Type} (xs : List α) (r : α → α → Bool)
    (ts : List (Test ι)) (x : ι → Bool) (l : List (ι → Bool)) (M : Nat)
    (pair : xs.Pairwise (fun i j => r i j = false))
    (can : α → (ι → Bool) → Prop)
    (has : ∀ i ∈ xs, ∃ s, can i s ∧ (∃ k, s k = true) ∧ keep ts x (change s x))
    (safe : ∀ i ∈ xs, ∀ j ∈ xs, r i j = false →
      ∀ a b, can i a → can j b → apart ts a b)
    (cover : ∀ y, keep ts x y → y ∈ l) (small : l.length ≤ 2^M) :
    xs.length ≤ M := by
  classical
  let choose := fun i => if h : i ∈ xs then Classical.choose (has i h) else fun _ => false
  have spec (i) (hi : i ∈ xs) :
      can i (choose i) ∧ (∃ k, choose i k = true) ∧ keep ts x (change (choose i) x) := by
    simp only [choose,dite_eq_left hi]
    exact Classical.choose_spec (has i hi)
  have a : (xs.map choose).Pairwise (apart ts) := by
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ pair
    intro i j hi hj e
    exact safe i hi j hj e _ _ (spec i hi).1 (spec j hj).1
  have h := cap ts (xs.map choose) x l M a
    (List.forall_mem_map.mpr (fun i hi => (spec i hi).2.1))
    (List.forall_mem_map.mpr (fun i hi => (spec i hi).2.2)) cover small
  simpa using h

end Sparse.Switch
#print axioms Sparse.Switch.greedy
#print axioms Sparse.Switch.incidence
#print axioms Sparse.Switch.sumBound
#print axioms Sparse.Switch.independent
#print axioms Sparse.Switch.expectation
#print axioms Sparse.Switch.transfer
#print axioms Sparse.Switch.extract
