import Hash
import Uniform
import LocalCost

namespace Sparse.Inner
open Sparse.Affine
variable {α : Type} {n b : Nat}

def put [DecidableEq α] (i : α) (x : α → Bool) (v : Bool) (j : α) :=
  if j = i then v else x j

def flip [DecidableEq α] (i : α) (x : α → Bool) (j : α) :=
  if j = i then !x j else x j

def random [DecidableEq α] : List α → Law (α → Bool)
  | [] => ⟨fun f => f (fun _ => false),fun _ _ => rfl,fun _ _ => rfl,
      fun _ _ h => h (fun _ => false)⟩
  | i::s => Affine.cross (random s) coin (put i)

theorem massRandom [DecidableEq α] (s : List α) : mass (random s) = 2^s.length := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [random,crossMass,ih,List.length_cons,Nat.pow_succ]; rfl

theorem fairAt [DecidableEq α] (s : List α) (i : α) (hi : i ∈ s)
    (f : (α → Bool) → Nat) : (random s).M (fun y => f (flip i y)) = (random s).M f := by
  induction s generalizing f with
  | nil => contradiction
  | cons j s ih =>
    simp only [random,Affine.cross,coin]
    by_cases e : i = j
    · subst j
      have eq (x : α → Bool) (v : Bool) : flip i (put i x v) = put i x (!v) := by
        funext k; by_cases h : k = i <;> simp [put,flip,h]
      simp only [eq,Bool.not_false,Bool.not_true,Nat.add_comm]
    · have eq (x : α → Bool) (v : Bool) : flip i (put j x v) = put j (flip i x) v := by
        funext k; by_cases h : k = i <;> simp [put,flip,h,e]
      simp only [eq]
      exact ih ((List.mem_cons.mp hi).resolve_left e)
        (fun y => f (put j y false) + f (put j y true))

abbrev Matrix (n b : Nat) := Fin n × Fin b → Bool
def asCol (z : Matrix n b) (i : Fin n) (j : Fin b) := z (i,j)
def matrixSites (n b : Nat) := cross (List.finRange n) (List.finRange b) Prod.mk

noncomputable def diff (l : List (Fin n)) (x y : Word n) (z : Matrix n b) (k : Fin b) :=
  hash l (asCol z) x k ^^ hash l (asCol z) y k

theorem independentOf (l : List (Fin n)) (x : Word n) (z : Matrix n b)
    (i : Fin n) (j k : Fin b) (h : i ∉ l ∨ k ≠ j) :
    hash l (asCol (flip (i,j) z)) x k = hash l (asCol z) x k := by
  induction l with
  | nil => simp [nullHash]
  | cons a l ih =>
    have t : i ∉ l ∨ k ≠ j := h.imp_left (fun u v => u (List.mem_cons_of_mem _ v))
    have u : (a,k) ≠ (i,j) := by
      intro e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      simp at h
    rw [linear,linear,ih t]
    simp only [asCol,flip,u,↓reduceIte]

theorem difference (l : List (Fin n)) (nd : l.Nodup) (x y : Word n) (z : Matrix n b)
    (i : Fin n) (hi : i ∈ l) (ne : x i ≠ y i) (j : Fin b) :
    diff l x y (flip (i,j) z) = toggle (diff l x y z) j := by
  funext k
  by_cases h : k = j
  · subst k
    simp only [toggle,↓reduceIte,diff]
    induction l with
    | nil => contradiction
    | cons a l ih =>
      obtain ⟨a0,nd'⟩ := List.nodup_cons.mp nd
      rw [linear,linear,linear,linear]
      rcases List.mem_cons.mp hi with e|m
      · subst a
        rw [independentOf _ x _ _ _ _ (.inl a0),independentOf _ y _ _ _ _ (.inl a0)]
        have eq : asCol (flip (i,j) z) i j = !(asCol z i j) := by simp [asCol,flip]
        rw [eq]
        cases u : x i <;> cases v : y i <;> simp [u,v] at ne <;> simp
      · have e : a ≠ i := fun e => a0 (e.symm ▸ m)
        have eq : asCol (flip (i,j) z) a j = asCol z a j := by simp [asCol,flip,e]
        rw [eq]
        have t := ih nd' m
        have aux : ∀ a b c d e f : Bool, (c ^^ d) = !(e ^^ f) →
            ((a ^^ c) ^^ (b ^^ d)) = !((a ^^ e) ^^ (b ^^ f)) := by decide
        exact aux _ _ _ _ _ _ t
  · simp only [diff,toggle,h,↓reduceIte,independentOf l _ z i j k (.inr h)]

theorem fairDiff (l : List (Fin n)) (nd : l.Nodup) (x y : Word n)
    (i : Fin n) (hi : i ∈ l) (ne : x i ≠ y i) (b : Nat) :
    Name.Fair (image (random (matrixSites n b)) (diff l x y)) := by
  intro j f
  have h : (i,j) ∈ matrixSites n b :=
    member _ _ _ _ _ (List.mem_finRange i) (List.mem_finRange j)
  have e := fairAt _ _ h (fun z => f (diff l x y z))
  simp only [difference l nd x y _ i hi ne j] at e
  exact e

open scoped Classical
noncomputable def zeroBit (v : Word b) := if v = fun _ => false then 1 else 0

theorem oneHit (s : List (Fin b)) (nd : s.Nodup) (x : Word b) :
    vary s x zeroBit ≤ 1 := by
  induction s generalizing x with
  | nil => simp [vary,zeroBit]; split <;> omega
  | cons i s ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    have eq : vary s (Name.set i x true) zeroBit = vary s (Name.set i x true) (fun _ => 0) := by
      apply varyCongr
      intro y hy
      have ne : y ≠ fun _ => false := by
        intro a
        have := hy i out
        simp [a,Name.set] at this
      simp [zeroBit,ne]
    rw [varyConst] at eq
    change vary s (Name.set i x false) zeroBit + vary s (Name.set i x true) zeroBit ≤ 1
    rw [eq,Nat.mul_zero,Nat.add_zero]
    exact ih nd _

theorem atom (p : Law (Vec b)) (h : Name.Fair p) :
    p.M zeroBit * 2^b ≤ mass p := by
  have a := p.mono _ _ (oneHit _ (List.nodup_finRange b))
  rw [Name.resample p h,List.length_finRange] at a
  exact a

noncomputable def collision (l : List (Fin n)) (x y : Word n) (z : Matrix n b) :=
  if hash l (asCol z) x = hash l (asCol z) y then 1 else 0

theorem collisionBound (l : List (Fin n)) (nd : l.Nodup) (x y : Word n)
    (i : Fin n) (hi : i ∈ l) (ne : x i ≠ y i) (b : Nat) :
    (random (matrixSites n b)).M (collision l x y) * 2^b ≤
    mass (random (matrixSites n b)) := by
  have w (z : Matrix n b) :
      diff l x y z = (fun _ => false) ↔ hash l (asCol z) x = hash l (asCol z) y := by
    constructor
    · intro h
      funext j
      simpa [diff] using congrFun h j
    · intro h; funext j; simp [diff,h]
  have z : (collision l x y : Matrix n b → Nat) = fun z => zeroBit (diff l x y z) := by
    funext t; simp [collision,zeroBit,w]
  rw [z]
  exact atom _ (fairDiff l nd x y i hi ne b)

end Sparse.Inner
#print axioms Sparse.Inner.massRandom
#print axioms Sparse.Inner.fairAt
#print axioms Sparse.Inner.independentOf
#print axioms Sparse.Inner.difference
#print axioms Sparse.Inner.fairDiff
#print axioms Sparse.Inner.oneHit
#print axioms Sparse.Inner.atom
#print axioms Sparse.Inner.collisionBound
