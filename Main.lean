import Surplus

namespace Sparse.Surplus
open Sparse.Pack Sparse.Cut Sparse.Elim Sparse.Inner Sparse.Lower

theorem eventualData (L s : Nat → Nat) (low : Near L) (high : SparseCut s) (K : Nat) :
    Eventually (fun n => ∃ h, n+s n+2 ≤ 2^h ∧ 0 < n ∧ K ≤ 2^n ∧
      (columns K+2)*(n-L n) ≤ n ∧ (columns K+2)*reserve (columns K) ≤ n ∧
      Scale.scale K*bits (s n) h ≤ 2^n) := by
  obtain ⟨i,a⟩ := low (columns K+2)
  obtain ⟨j,b⟩ := high (Scale.scale K*7)
  refine ⟨i+j+K+(columns K+2)*reserve (columns K)+1,?_⟩
  intro n hn
  obtain ⟨h,r,c⟩ := b n (by omega)
  have p : 0 < h := by cases h <;> first | simp at r | omega
  have t : bits (s n) h ≤ 7*((s n+1)*h) := by
    unfold bits
    have k := Nat.mul_le_mul_right (s n) (show 4 ≤ 4*h by omega)
    rw [Nat.succ_mul (s n) h,Nat.add_mul,Nat.mul_right_comm h 2 (s n),Nat.mul_comm (s n) h]
    rw [Nat.mul_assoc] at k
    omega
  rw [Nat.mul_assoc] at c
  exact ⟨h,r,by omega,Nat.le_trans (by omega) (exp n),a n (by omega),by omega,
    Nat.le_trans (Nat.mul_le_mul_left _ t) c⟩

theorem sharpen {N X G D : Nat}
    (h : (83*N+37*X)*(4336*D) ≤ 40*G*(4336*D)+4336*N) :
    (83*D-1)*N + 37*D*X ≤ 40*D*G := by
  rw [show (83*N+37*X)*(4336*D) = 4336*(83*D*N+37*D*X) by
    rw [Nat.add_mul,Nat.mul_add];congr 1 <;> ac_rfl,
    show 40*G*(4336*D) = 4336*(40*D*G) by ac_rfl] at h
  by_cases e : D = 0
  · simp [e]
  rw [Nat.sub_mul,Nat.one_mul]
  have b := Nat.mul_le_mul_right N (show 1 ≤ 83*D by omega)
  rw [Nat.one_mul] at b
  omega

theorem leading (L s : Nat → Nat) (low : Near L) (high : SparseCut s)
    (D : Nat) (p : 0 < D) :
    Eventually (fun n => ∀ {w g : Nat} {a : Index (2^n) n}
      {f : (Source (2^n) w → Bool) → Bool},
      Circuit _ g f → Gap a (L n) (s n) f → (83*D-1)*2^n ≤ 40*D*g) := by
  obtain ⟨i,h⟩ := eventualData L s low high (4336*D)
  refine ⟨i,?_⟩
  intro n hn w g a f c v
  obtain ⟨u,b,k,l,r,t,q⟩ := h n hn
  have z := fixed c v b k (by omega) l r t q
  simpa only [Nat.mul_zero,Nat.add_zero] using
    (sharpen (N:=2^n) (D:=D) (G:=g) (X:=0) (by simpa only [Nat.mul_zero,Nat.add_zero] using z))

theorem stability (L s : Nat → Nat) (low : Near L) (high : SparseCut s)
    (D : Nat) (p : 0 < D) :
    Eventually (fun n => ∀ {w : Nat} {a : Index (2^n) n} (t : Chain (Source (2^n) w)),
      Clean t → Small t → size t ≤ 3*2^n → Gap a (L n) (s n) (eval t) →
      (83*D-1)*2^n + 37*D*excess t ≤ 40*D*size t) := by
  obtain ⟨i,h⟩ := eventualData L s low high (4336*D)
  refine ⟨i,?_⟩
  intro n hn w a t cl sm ceil v
  obtain ⟨u,b,k,l,r,x,q⟩ := h n hn
  have pos : 0 < 4336*D := by omega
  obtain ⟨z,bp,evq,wt,sz⟩ := pack t (4336*D) pos cl sm Expr.lit (fun _ => pos)
  simp only [area,zeroLoad,Nat.add_zero] at sz
  have eq : eval z = eval t := funext evq
  have lq : load z = load t := funext wt
  have e : excess t = excess z := by unfold excess reads;rw [lq]
  rw [← eq] at v
  rw [e,← sz]
  exact sharpen (packed bp v b k pos l (by omega) r x q)

end Sparse.Surplus
#print axioms Sparse.Surplus.eventualData
#print axioms Sparse.Surplus.sharpen
#print axioms Sparse.Surplus.leading
#print axioms Sparse.Surplus.stability
