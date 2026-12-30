import Absorb

namespace Sparse.Scale
open Sparse.Stage Sparse.Select Sparse.Neighborhood Sparse.Affine
variable {N K W M e m C G δ F : Nat}

theorem budget (k : 0 < K) (big : N ≤ K*δ)
    (mc : (2*K*F)*M ≤ N) (er : (2*K*F)*e ≤ m) :
    F*(m*M+N*e) ≤ m*δ := by
  have b := Nat.mul_le_mul_left m mc
  have c := Nat.mul_le_mul_left N er
  have q := Nat.add_le_add b c
  have h : (2*K)*(F*(m*M+N*e)) ≤ m*N+N*m := by
    rw [Nat.mul_add,Nat.mul_add]
    exact Nat.le_trans (Nat.le_of_eq (by congr 1 <;> ac_rfl)) q
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*K by omega)
  apply Nat.le_trans h
  have v := Nat.mul_le_mul_left m big
  rw [Nat.mul_comm N m,← Nat.two_mul]
  exact Nat.le_trans (Nat.mul_le_mul_left 2 v) (Nat.le_of_eq (by ac_rfl))

def resolution (K : Nat) := 2*K+1
def support (K : Nat) := resolution K*resolution K
def scale (K : Nat) := 2*K*factor K (resolution K)+4+2^(radius (resolution K)*resolution K+1)
def order (K : Nat) := radius (resolution K)*resolution K*(support K+1)^K

theorem parameters (k : 0 < K) (large : K ≤ N) (g : G ≤ 3*N) (cut : C*K ≤ G) :
    let δ := N/K+1
    N < K*(δ+1) ∧ G+1 < K*(4*δ+1) ∧ G+C+2 ≤ 8*N ∧ C ≤ 3*δ ∧
      0 < δ ∧ K*δ ≤ 2*N := by
  have x := Nat.div_mul_le_self N K
  have y := Nat.mod_add_div N K
  have z := Nat.mod_lt N k
  rw [Nat.mul_comm] at x
  have v : N < K*(N/K+1) := by rw [Nat.mul_succ];omega
  have c : C ≤ 3*(N/K+1) := by
    apply Nat.le_of_mul_le_mul_left _ k
    rw [Nat.mul_comm K C,Nat.mul_left_comm K 3]
    omega
  have h : C ≤ C*K := by simpa using Nat.mul_le_mul_left C (show 1 ≤ K from k)
  rw [Nat.mul_succ] at v
  dsimp only
  rw [Nat.mul_succ K (4*_ ),Nat.mul_left_comm K 4,Nat.mul_succ K (N/K+1),Nat.mul_succ K (N/K)]
  exact ⟨by omega,by omega,by omega,c,Nat.succ_pos _,by omega⟩

theorem wide (k : 0 < K) : 2*support K+2 ≤ radius (resolution K)*resolution K := by
  unfold support radius
  rw [Nat.add_mul,Nat.mul_right_comm (resolution K) 2,Nat.one_mul,Nat.mul_comm _ 2]
  have h : 2 ≤ resolution K := by unfold resolution;omega
  omega

end Sparse.Scale
#print axioms Sparse.Scale.budget
#print axioms Sparse.Scale.parameters
#print axioms Sparse.Scale.wide
