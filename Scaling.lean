import Finite

namespace Sparse.Scale
open Sparse.Stage Sparse.Select Sparse.Neighborhood
variable {U x y a b : Nat}

def Bound (U x a : Nat) := x ≤ a*U

theorem Bound.add (p : Bound U x a) (q : Bound U y b) : Bound U (x+y) (a+b) := by
  unfold Bound; rw [Nat.add_mul];exact Nat.add_le_add p q

theorem Bound.left (p : Bound U x a) (c : Nat) : Bound U (c*x) (c*a) := by
  unfold Bound; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ p

theorem Bound.right (p : Bound U x a) (c : Nat) : Bound U (x*c) (a*c) := by
  unfold Bound; rw [Nat.mul_right_comm a]; exact Nat.mul_le_mul_right _ p

theorem Bound.capCost (p : Bound U x a) (d k : Nat) : Bound U (cap x d k) (cap a d k) :=
  ((p.add (p.right d)).add (p.right d)).right _

theorem Bound.errors (p : Bound U x a) (K passes : Nat) :
    Bound U (missBound K x passes) (missBound K a passes) :=
  (p.add (p.right _)).add ((p.capCost _ _).left _)

theorem Bound.distortion {N e : Nat} (p : Bound U x a) (q : Bound U (N*e) 1)
    (D j : Nat) : Bound U (Name.allowance N D x e j) (Name.allowance 1 D a 1 j) := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [Name.allowance,Name.allowance]
    apply Bound.add ((p.left 3).add (ih.left _))
    rw [Nat.mul_left_comm,Nat.one_mul,Nat.mul_one]
    exact q.left 3

def slots (K : Nat) := 8*(4*K+1)^K*(2*(2*K+1)+1)
def amp (K W : Nat) :=
  let A := Name.allowance 1 81 (missBound K 1 K) 1 K
  let P := cap 1 (4*K+1) K
  (1+2*P+8*A)*amplification W*W + P + 2*((slots K*W)*1+W*(8*A))
def fail (K W : Nat) :=
  (cap 1 (4*K+1) K + Name.allowance 1 81 (missBound K 1 K) 1 K*8)*2^(W+1)
def conflicts (K : Nat) :=
  8*(missBound K 1 K+81*Name.allowance 1 81 (missBound K 1 K) 1 K)
def factor (K W : Nat) := 1+cap 1 (4*K+1) K+amp K W+fail K W+conflicts K

theorem massCap (m M d k : Nat) : m*cap M d k = cap (m*M) d k := by
  unfold cap; rw [← Nat.mul_assoc,Nat.mul_add,Nat.mul_add,← Nat.mul_assoc m M]

theorem massMiss (m M K : Nat) : m*missBound K M K = missBound K (m*M) K := by
  unfold missBound
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm m 18,massCap,Nat.mul_assoc m M]

end Sparse.Scale
#print axioms Sparse.Scale.Bound.add
#print axioms Sparse.Scale.Bound.left
#print axioms Sparse.Scale.Bound.right
#print axioms Sparse.Scale.Bound.capCost
#print axioms Sparse.Scale.Bound.errors
#print axioms Sparse.Scale.Bound.distortion
#print axioms Sparse.Scale.massCap
#print axioms Sparse.Scale.massMiss
