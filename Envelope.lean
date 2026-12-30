import Main
import Stability

namespace Sparse.Surplus
open Sparse.Pack Sparse.Elim Sparse.Inner Sparse.Lower Sparse.Savings

theorem large {N G Q B D : Nat} (p : 0 < D) (big : 3*N ≤ G)
    (prior : (2*N+Q+B)*(185*D) ≤ G*(185*D+1)+2*N) :
    (83*D-1)*N + 37*D*Q ≤ 40*D*G := by
  have a : 1 ≤ 83*D := by omega
  have b := Nat.mul_le_mul_left (15*D-1) big
  rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul,Nat.one_mul] at b
  rw [Nat.sub_mul, Nat.one_mul]
  have c := Nat.mul_le_mul_right N a
  rw [Nat.one_mul] at c
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_add G, Nat.mul_one] at prior
  rw [Nat.mul_comm (2*N), Nat.mul_comm Q, Nat.mul_comm G] at prior
  simp only [Nat.mul_assoc] at prior b
  rw [Nat.mul_left_comm D 2] at prior
  rw [Nat.mul_left_comm D 3] at b
  rw [Nat.mul_assoc 83] at c
  rw [Nat.mul_assoc 83,Nat.mul_assoc 37,Nat.mul_assoc 40]
  have h := Nat.mul_le_mul_right G (show 1 ≤ 15*D by omega)
  rw [Nat.one_mul,Nat.mul_assoc 15] at h
  omega

theorem allSizes (L s : Nat → Nat) (low : Near L) (high : SparseCut s)
    (D : Nat) (p : 0 < D) :
    Eventually (fun n => ∀ {w : Nat} {a : Index (2^n) n} (t : Chain (Source (2^n) w)),
      Clean t → Small t → Gap a (L n) (s n) (eval t) →
      (83*D-1)*2^n + 37*D*excess t ≤ 40*D*size t) := by
  obtain ⟨i,u⟩ := stability L s low high D p
  obtain ⟨j,v⟩ := Sparse.Stability.stability L s low high (185*D) (by omega)
  refine ⟨i+j,?_⟩
  intro n hn w a t cl sm g
  by_cases h : size t ≤ 3*2^n
  · exact u n (by omega) t cl sm h g
  exact large p (by omega) (v n (by omega) t cl sm g)

theorem envelope (L s : Nat → Nat) (low : Near L) (high : SparseCut s)
    (D T : Nat) (p : 0 < D) (q : 0 < T) :
    Eventually (fun n => ∀ {w g : Nat} {a : Index (2^n) n}
      {f : (Source (2^n) w → Bool) → Bool},
      Circuit _ g f → Gap a (L n) (s n) f →
      ∃ t : Chain (Source (2^n) w), eval t = f ∧ Clean t ∧ Small t ∧ size t ≤ g ∧
        (83*D-1)*2^n + 37*D*excess t ≤ 40*D*size t ∧
        (2*2^n+excess t+credit t)*T ≤ size t*(T+1)+2*2^n ∧
        load t onlyWitness ≤ 3*credit t) := by
  obtain ⟨i,u⟩ := allSizes L s low high D p
  obtain ⟨j,v⟩ := Sparse.Stability.stability L s low high T q
  refine ⟨i+j,?_⟩
  intro n hn w g a f c gap
  obtain ⟨t,rfl,cl,sm,b⟩ := normalize c
  exact ⟨t,rfl,cl,sm,b,u n (by omega) t cl sm gap,v n (by omega) t cl sm gap,third t⟩

end Sparse.Surplus
#print axioms Sparse.Surplus.large
#print axioms Sparse.Surplus.allSizes
#print axioms Sparse.Surplus.envelope
