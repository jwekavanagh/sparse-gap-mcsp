import StrongTwo
import Limit

namespace Sparse.Stability
open Sparse.Pack Sparse.Elim Sparse.Inner Sparse.Extract Sparse.Savings Sparse.Lower
variable {m n L s w h T : Nat}

def loss (M T : Nat) := 7*M+1+5*(M*(2*T+1))

theorem finite (q : Chain (Source m w)) (cl : Clean q) (sm : Small q)
    {a : Index m n} (v : Gap a L s (eval q)) (room : n+s+2 ≤ 2^h)
    (p : 0 < n) (k : 0 < T)
    (low : (12*needed T+2)*(n-L) ≤ n)
    (large : (12*needed T+2)*reserve (12*needed T) ≤ n)
    (sparse : loss (bits s h) T*T ≤ m) :
    (2*m+excess q+credit q)*T ≤ size q*(T+1)+2*m := by
  obtain ⟨t,bp,evq,wt,sz⟩ := pack q T k cl sm Expr.lit (fun _ => k)
  simp only [area,zeroLoad,Nat.add_zero] at sz
  have eq : eval t = eval q := funext evq
  have loadEq : load t = load q := funext wt
  have ex : excess q = excess t := by unfold excess reads; rw [loadEq]
  have cr : credit q = credit t := by unfold credit wk; rw [loadEq]
  rw [ex,cr,← sz]
  rw [← eq] at v
  have j := slotCount T t bp
  have used := usedBound t _ (nonemptyGap v) _ _ (Inner.cover v) (smallWords a room)
  obtain ⟨i,l⟩ := classify t
  have z : load t onlyRaw + load t onlyWitness ≤ load t (fun _ => 1) := by
    rw [← loadAdd]
    apply loadMono
    rintro (i|(_|_)) <;> simp [onlyRaw,onlyWitness]
  have slot : 2*m+supply t+excess t ≤ size t+(once t).length+2*bits s h+1 := by
    unfold supply;omega
  have exp (j : Nat) : j ≤ 2^j := by
    induction j with
    | zero => decide
    | succ j ih => have : 0 < 2^j := Nat.pow_pos (by decide); rw [Nat.pow_succ]; omega
  obtain ⟨u,d⟩ := ample (needed T) _ (exp _) low large
  obtain ⟨fair,same,pos,yes,law,rel⟩ := yesLaw v u p (T*(2*T+1))
  have err : 4*deviation m n (12*needed T) (omitCountFor n L (12*needed T)) (T*(2*T+1)) ≤ Affine.mass (sampled m n (12*needed T)) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos p (Nat.pow_pos (by decide : 0 < 2) (n:=12*needed T)))
    rw [Nat.mul_assoc,rel,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ d

  have b := Strong.improved t bp (a.slot (fun _ => false)) _ _ _ fair same pos law err yes _
    (Inner.cover v) (smallWords a room) slot _ (nonemptyGap v)
  have c : (2*m+excess t+credit t)*(T+1) ≤
      (size t+cuts t+loss (bits s h) T)*(T+1)+m := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.le_refl _)
      (Nat.le_add_left _ (heavy t)))) ?_
    simpa only [loss,Nat.add_assoc] using b
  have d1 := Nat.mul_le_mul_right T c
  rw [Nat.add_mul (_ * (T+1)) m T,Nat.mul_right_comm _ (T+1),Nat.mul_right_comm (size t+cuts t+_) (T+1)] at d1
  have d2 : (size t+cuts t+loss (bits s h) T)*T ≤ size t*(T+1)+m := by
    have cut := cutCount T t bp
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_succ]
    omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos T)
  change _ * (T+1) ≤ _ * (T+1)
  have d3 := Nat.mul_le_mul_right (T+1) d2
  rw [Nat.add_mul _ m (T+1),Nat.mul_succ m] at d3
  rw [Nat.add_mul _ (2*m) (T+1),Nat.mul_assoc 2 m,Nat.mul_succ m]
  omega

def scale (T : Nat) := (8+5*(2*T+1))*7*T

theorem lossBound (s h T : Nat) (p : 0 < h) :
    loss (bits s h) T * T ≤ scale T * ((s+1)*h) := by
  have a : 1 ≤ bits s h := by unfold bits;omega
  have b : bits s h ≤ 7*((s+1)*h) := by
    unfold bits
    have k := Nat.mul_le_mul_right s (show 4 ≤ 4*h by omega)
    rw [Nat.succ_mul s h,Nat.add_mul,Nat.mul_right_comm h 2 s,Nat.mul_comm s h]
    rw [Nat.mul_assoc] at k
    omega
  have u := Nat.mul_le_mul_left (8+5*(2*T+1)) b
  have v : loss (bits s h) T ≤ (8+5*(2*T+1))*bits s h := by
    unfold loss
    rw [Nat.add_mul,Nat.mul_assoc 5 (2*T+1),Nat.mul_comm (2*T+1)]
    omega
  exact Nat.le_trans (Nat.mul_le_mul_right T (Nat.le_trans v u))
    (Nat.le_of_eq (by unfold scale; ac_rfl))


theorem stability (L s : Nat → Nat) (low : Near L) (high : SparseCut s)
    (T : Nat) (k : 0 < T) :
    Eventually (fun n => ∀ {w : Nat} {a : Index (2^n) n} (q : Chain (Source (2^n) w)),
      Clean q → Small q → Gap a (L n) (s n) (eval q) →
      (2*2^n+excess q+credit q)*T ≤ size q*(T+1)+2*2^n) := by
  obtain ⟨i,hi⟩ := low (12*needed T+2)
  obtain ⟨j,hj⟩ := high (scale T)
  refine ⟨i+j+(12*needed T+2)*reserve (12*needed T)+1,?_⟩
  intro n hn w a q cl sm v
  obtain ⟨h,r,b⟩ := hj n (by omega)
  have p : 0 < h := by
    cases h with
    | zero => simp at r
    | succ => omega
  exact finite q cl sm v r (by omega) k (hi n (by omega)) (by omega)
    (Nat.le_trans (lossBound _ _ _ p) b)

end Sparse.Stability
#print axioms Sparse.Stability.finite
#print axioms Sparse.Stability.lossBound
#print axioms Sparse.Stability.stability
