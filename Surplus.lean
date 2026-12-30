import Limit
import Scaled

namespace Sparse.Surplus
open Sparse.Pack Sparse.Cut Sparse.Elim Sparse.Inner Sparse.Lower Sparse.Affine
variable {m n g w K L s h : Nat}

def joint (K : Nat) := Scale.scale K * pairs (Scale.order K)
def columns (K : Nat) := 12*joint K

theorem exp (j : Nat) : j ≤ 2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have : 0 < 2^j := Nat.pow_pos (by decide)
    rw [Nat.pow_succ];omega

theorem relative {d e mass b C q : Nat} (p : 0 < n)
    (rel : e*(n*2^b) = mass*(pairs d*(n+q*2^b)))
    (bound : 4*(C*pairs d*(n+q*2^b)) ≤ n*2^b) :
    C*e ≤ mass := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos p (Nat.pow_pos (by decide : 0 < 2) (n:=b)))
  rw [Nat.mul_assoc,rel,Nat.mul_left_comm,← Nat.mul_assoc C]
  exact Nat.mul_le_mul_left _ (by omega)

theorem packed {a : Index m n} {t : Chain (Source m w)}
    (pt : Packed K t) (v : Gap a L s (eval t)) (room : n+s+2 ≤ 2^h)
    (p : 0 < n) (k : 0 < K) (large : K ≤ m) (ceil : size t ≤ 3*m)
    (low : (columns K+2)*(n-L) ≤ n)
    (space : (columns K+2)*reserve (columns K) ≤ n)
    (sparse : Scale.scale K*bits s h ≤ m) :
    (83*m+37*excess t)*K ≤ 40*size t*K + 4336*m := by
  obtain ⟨u,d⟩ := ample (joint K) (columns K) (exp _) low space
  obtain ⟨fair,same,pos,yes,law,rel⟩ := yesLaw v u p (Scale.order K)
  have err := relative (C:=Scale.scale K) p rel d
  exact Scale.normalized (a.slot (fun _ => false)) pt k large ceil fair same pos law err yes
    _ (Inner.cover v) (smallWords a room) _ (nonemptyGap v) sparse

theorem fixed {a : Index m n} {f : (Source m w → Bool) → Bool}
    (c : Circuit _ g f) (v : Gap a L s f) (room : n+s+2 ≤ 2^h)
    (p : 0 < n) (k : 0 < K) (large : K ≤ m)
    (low : (columns K+2)*(n-L) ≤ n)
    (space : (columns K+2)*reserve (columns K) ≤ n)
    (sparse : Scale.scale K*bits s h ≤ m) :
    83*m*K ≤ 40*g*K + 4336*m := by
  by_cases big : 3*m ≤ g
  · exact Nat.le_trans (Nat.mul_le_mul_right K (show 83*m ≤ 40*g by omega)) (Nat.le_add_right _ _)
  obtain ⟨t,eq,pt,sz,_⟩ := gapForest c v room K k
  subst f
  have b := packed pt v room p k large (by omega) low space sparse
  exact Nat.le_trans (Nat.mul_le_mul_right K (Nat.le_add_right _ _))
    (Nat.le_trans b (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ sz)) _))

end Sparse.Surplus
#print axioms Sparse.Surplus.exp
#print axioms Sparse.Surplus.relative
#print axioms Sparse.Surplus.packed
#print axioms Sparse.Surplus.fixed
