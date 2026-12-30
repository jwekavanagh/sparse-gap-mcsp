import Lookup

namespace Sparse.Inner
open Sparse.Affine
open scoped Classical
variable {m n b : Nat} {α β : Type}

def pairs : Nat → Nat
  | 0 => 0
  | k+1 => k + pairs k

theorem twicePairs (k : Nat) : 2*pairs k + k = k*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pairs,Nat.succ_mul k (k+1),Nat.mul_succ k k]; omega

theorem pairsMono {i j : Nat} (h : i ≤ j) : pairs i ≤ pairs j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero h]; exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e]; exact Nat.le_refl _
    · have := ih (by omega); rw [pairs]; omega

noncomputable def costPair (a : Index m n) (q : Nat) (i j : Fin m) (w : Seed n b) :=
  if i = j then 0 else collision (retained q w.1) (a.addr i) (a.addr j) w.2

noncomputable def conflicts (a : Index m n) (q : Nat) (w : Seed n b) :
    List (Fin m) → Nat
  | [] => 0
  | i::s => (s.map fun j => costPair a q i j w).sum + conflicts a q w s

theorem term (s : List α) (f : α → Nat) (i : α) (hi : i ∈ s) :
    f i ≤ (s.map f).sum := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hi
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons]; omega

theorem unique (a : Index m n) (q : Nat) (s : List (Fin m)) (w : Seed n b)
    (h : conflicts a q w s = 0) : UniqueOn s (fun i => key q w (a.addr i)) := by
  induction s with
  | nil => simp [UniqueOn]
  | cons i s ih =>
    rw [conflicts] at h
    have head (j) (hj : j ∈ s) (eq : key q w (a.addr i) = key q w (a.addr j)) : i = j := by
      by_cases e : i = j
      · exact e
      have z := term s (fun j => costPair a q i j w) j hj
      have k : costPair a q i j w = 1 := by
        unfold key at eq
        simp [costPair,e,collision,eq]
      rw [k] at z
      omega
    intro j hj l hl eq
    rcases List.mem_cons.mp hj with rfl|u <;> rcases List.mem_cons.mp hl with rfl|v
    · rfl
    · exact head _ v eq
    · exact (head _ u eq.symm).symm
    · exact ih (by omega) _ u _ v eq

def pairError (n b q : Nat) := (n+q*2^b)*mass (random (matrixSites n b))

theorem pairBound (a : Index m n) (q : Nat) (i j : Fin m) (b : Nat) :
    (seeds n b).M (costPair a q i j) * 2^b ≤ pairError n b q := by
  by_cases e : i = j
  · subst j; unfold costPair; simp [constM]
  have ne : a.addr i ≠ a.addr j := by
    intro k
    have t := congrArg a.slot k
    simp [a.left,e] at t
  unfold costPair
  simp only [e,↓reduceIte]
  exact collide q _ _ ne b

theorem rowBound (a : Index m n) (q : Nat) (i : Fin m) (s : List (Fin m)) (b : Nat) :
    (seeds n b).M (fun w => (s.map fun j => costPair a q i j w).sum) * 2^b ≤
      s.length * pairError n b q := by
  induction s with
  | nil => simp [constM]
  | cons j s ih =>
    simp only [List.map_cons,List.sum_cons,(seeds n b).add,Nat.add_mul,List.length_cons,
      Nat.succ_mul s.length]
    have k := pairBound a q i j b
    omega

theorem unionBound (a : Index m n) (q : Nat) (s : List (Fin m)) (b : Nat) :
    (seeds n b).M (fun w => conflicts a q w s) * 2^b ≤
      pairs s.length * pairError n b q := by
  induction s with
  | nil => simp [conflicts,pairs,constM]
  | cons i s ih =>
    simp only [conflicts,(seeds n b).add,Nat.add_mul,List.length_cons,pairs]
    exact Nat.add_le_add (rowBound a q i s b) ih

end Sparse.Inner
#print axioms Sparse.Inner.twicePairs
#print axioms Sparse.Inner.pairsMono
#print axioms Sparse.Inner.term
#print axioms Sparse.Inner.unique
#print axioms Sparse.Inner.pairBound
#print axioms Sparse.Inner.rowBound
#print axioms Sparse.Inner.unionBound
