import Scaling

namespace Sparse.Scale
open Sparse.Stage Sparse.Select Sparse.Neighborhood
variable {N K W M e m C G δ : Nat}

theorem volumeCost (small : G+C+2 ≤ 8*N) :
    Bound (m*M+N*e) (((G+C+2)*(4*K+1)^K*(2*(2*K+1)+1))*(W*e)) ((slots K*W)*1) := by
  unfold Bound
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ small)))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.le_add_left (N*e) (m*M)))
  rw [Nat.mul_one]
  unfold slots
  exact Nat.le_of_eq (by ac_rfl)

theorem absorb (pos : 0 < m) (small : G+C+2 ≤ 8*N) (cut : C ≤ 3*δ)
    (unit : factor K W*(m*M+N*e) ≤ m*δ) :
    let R := m*missBound K M K
    M ≤ δ ∧ cap M (4*K+1) K ≤ δ ∧
    enough m N M K W G C K K 81 R e δ ∧
    (2*C+9*δ)*m + 8*(R+81*Name.allowance N 81 R e K) ≤ (16*δ)*m := by
  let U := m*M+N*e
  have p : Bound U (m*M) 1 := by unfold Bound U;rw [Nat.one_mul];omega
  have q : Bound U (N*e) 1 := by unfold Bound U;rw [Nat.one_mul];omega
  have h : Bound U (m*cap M (4*K+1) K) (cap 1 (4*K+1) K) := by
    rw [massCap];exact p.capCost _ _
  have r : Bound U (m*missBound K M K) (missBound K 1 K) := by
    rw [massMiss];exact p.errors _ _
  have a := r.distortion q 81 K
  have pay {x c} (b : Bound U x c) (k : c ≤ factor K W) : x ≤ m*δ :=
    Nat.le_trans b (Nat.le_trans (Nat.mul_le_mul_right _ k) unit)
  have u := pay p (by unfold factor;omega)
  have v := pay h (by unfold factor;omega)
  refine ⟨Nat.le_of_mul_le_mul_left u pos,Nat.le_of_mul_le_mul_left v pos,⟨?_,?_⟩,?_⟩
  · exact pay (c:=amp K W) (((((p.add (h.left 2)).add (a.left 8)).right
      (amplification W)).right W).add h |>.add
        (((volumeCost small).add ((a.left 8).left W)).left 2)) (by unfold factor;omega)
  · exact pay (c:=fail K W) ((h.add (a.right 8)).right _) (by unfold factor;omega)
  have b := pay (c:=conflicts K) ((r.add (a.left 81)).left 8) (by unfold factor;omega)
  have t := Nat.mul_le_mul_right m (show 2*C+9*δ ≤ 15*δ by omega)
  rw [Nat.mul_comm m δ] at b
  rw [Nat.mul_assoc 15] at t
  rw [Nat.mul_assoc 16]
  omega

end Sparse.Scale
#print axioms Sparse.Scale.volumeCost
#print axioms Sparse.Scale.absorb
