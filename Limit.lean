import Two

namespace Sparse.Lower
open Sparse.Pack Sparse.Inner
variable {m n g L s h T w : Nat}

theorem finiteLoss (m g C D T : Nat) (cut : C*T ≤ g) (err : D*T ≤ m)
    (bound : 2*m*(T+1) ≤ (g+C+D)*(T+1)+m) :
    2*m*T ≤ g*T+4*m := by
  by_cases big : 2*m ≤ g
  · exact Nat.le_trans (Nat.mul_le_mul_right _ big) (Nat.le_add_right _ _)
  have k := Nat.mul_le_mul_right T bound
  have b : C*T + D*T ≤ 3*m := by omega
  have t := Nat.mul_le_mul_right (T+1) b
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos T)
  change 2*m*T*(T+1) ≤ (g*T+4*m)*(T+1)
  rw [Nat.add_mul,Nat.mul_right_comm (2*m) (T+1),Nat.mul_right_comm (g+C+D) (T+1),
      Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul] at k
  rw [Nat.add_mul] at t
  rw [Nat.add_mul,Nat.mul_assoc 4,Nat.mul_succ m]
  rw [Nat.mul_assoc 3,Nat.mul_succ m] at t
  omega

theorem ample (j b : Nat) (room : 12*j ≤ 2^b)
    (low : (12*j+2)*(n-L) ≤ n) (large : (12*j+2)*reserve b ≤ n) :
    reserve b ≤ L ∧ 4*(j*(n+omitCountFor n L b * 2^b)) ≤ n*2^b := by
  have a : 12*j*(n-L) ≤ n := by rw [Nat.add_mul] at low; omega
  have d : 12*j*reserve b ≤ n := by rw [Nat.add_mul] at large; omega
  have c : reserve b ≤ L := by
    rw [Nat.add_mul] at low large; omega
  have q : 12*j*omitCountFor n L b ≤ n+n := by
    have h : omitCountFor n L b ≤ (n-L)+reserve b := by unfold omitCountFor; omega
    have k := Nat.mul_le_mul_left (12*j) h
    rw [Nat.mul_add] at k
    omega
  have u := Nat.mul_le_mul_right (2^b) q
  have v := Nat.mul_le_mul_right n room
  rw [Nat.mul_assoc,Nat.mul_assoc 12,Nat.add_mul] at u
  rw [Nat.mul_assoc,Nat.mul_comm (2^b) n] at v
  refine ⟨c,?_⟩
  rw [Nat.mul_add j]
  omega

def error (M T : Nat) := 3*M+1+5*(M*(2*T+1))
def needed (T : Nat) := Inner.pairs (T*(2*T+1))

theorem fixed {a : Index m n} {f : (Source m w → Bool) → Bool}
    (c : Circuit _ g f) (v : Gap a L s f) (room : n+s+2 ≤ 2^h)
    (p : 0 < n) (k : 0 < T)
    (low : (12*needed T+2)*(n-L) ≤ n)
    (large : (12*needed T+2)*reserve (12*needed T) ≤ n)
    (sparse : error (bits s h) T*T ≤ m) :
    2*m*T ≤ g*T + 4*m := by
  have exp (j : Nat) : j ≤ 2^j := by
    induction j with
    | zero => decide
    | succ j ih => have : 0 < 2^j := Nat.pow_pos (by decide); rw [Nat.pow_succ]; omega
  obtain ⟨u,d⟩ := ample (needed T) _ (exp _) low large
  obtain ⟨t,_,_,_,cut,b⟩ := gapTwo (J:=T) c v room u p k d
  apply finiteLoss _ _ _ _ _ cut sparse
  apply Nat.le_trans (Nat.mul_le_mul_right (T+1)
    (show 2*m ≤ 2*m+excess t+Extract.reused t by omega))
  unfold error
  simpa only [Nat.add_assoc] using b

def factor (T : Nat) := (4+5*(2*T+1))*7*T

theorem errorBound (s h T : Nat) (p : 0 < h) :
    error (bits s h) T * T ≤ factor T * ((s+1)*h) := by
  have a : 1 ≤ bits s h := by unfold bits;omega
  have b : bits s h ≤ 7*((s+1)*h) := by
    unfold bits
    have k := Nat.mul_le_mul_right s (show 4 ≤ 4*h by omega)
    rw [Nat.succ_mul s h,Nat.add_mul,Nat.mul_right_comm h 2 s,Nat.mul_comm s h]
    rw [Nat.mul_assoc] at k
    omega
  have u := Nat.mul_le_mul_left (4+5*(2*T+1)) b
  have v : error (bits s h) T ≤ (4+5*(2*T+1))*bits s h := by
    unfold error
    rw [Nat.add_mul,Nat.mul_assoc 5 (2*T+1),Nat.mul_comm (2*T+1)]
    omega
  exact Nat.le_trans (Nat.mul_le_mul_right T (Nat.le_trans v u))
    (Nat.le_of_eq (by unfold factor; ac_rfl))

def Eventually (p : Nat → Prop) := ∃ n₀, ∀ n ≥ n₀, p n

/-- U = s+1 is the first rejected size. Integer forms of the
sublinear YES deficit and sparse description-count hypotheses. -/
def Near (L : Nat → Nat) :=
  ∀ C : Nat, Eventually (fun n => C*(n-L n) ≤ n)
def SparseCut (s : Nat → Nat) :=
  ∀ C : Nat, Eventually (fun n => ∃ h : Nat, n+s n+2 ≤ 2^h ∧ C*((s n+1)*h) ≤ 2^n)

theorem asymptotic (L s : Nat → Nat) (low : Near L) (high : SparseCut s)
    (T : Nat) (k : 0 < T) :
    Eventually (fun n => ∀ {w g : Nat} {a : Index (2^n) n}
      {f : (Source (2^n) w → Bool) → Bool},
      Circuit _ g f → Gap a (L n) (s n) f → 2*2^n*T ≤ g*T + 4*2^n) := by
  obtain ⟨i,hi⟩ := low (12*needed T+2)
  obtain ⟨j,hj⟩ := high (factor T)
  refine ⟨i+j+(12*needed T+2)*reserve (12*needed T)+1,?_⟩
  intro n hn w g a f c v
  obtain ⟨h,r,b⟩ := hj n (by omega)
  have p : 0 < h := by
    cases h with
    | zero => simp at r
    | succ => omega
  exact fixed c v r (by omega) k (hi n (by omega)) (by omega)
    (Nat.le_trans (errorBound _ _ _ p) b)

theorem indexing (n : Nat) : Nonempty (Index (2^n) n) := by
  suffices ∀ m, (codes n).length = m → Nonempty (Index m n) from this _ (sizeCodes _)
  intro m h
  subst m
  have e (x : Word n) := List.mem_iff_get.mp (includesCode x)
  let j := fun x => Classical.choose (e x)
  have r (x) : (codes n).get (j x) = x := Classical.choose_spec (e x)
  refine ⟨(codes n).get,j,?_,r⟩
  intro i
  have t := r ((codes n).get i)
  apply Fin.ext
  exact (distinctCodes n).getElem_inj.mp t

theorem leadingTwo (L s : Nat → Nat) (low : Near L) (high : SparseCut s)
    (D : Nat) (p : 0 < D) :
    Eventually (fun n => ∀ {w g : Nat} {a : Index (2^n) n}
      {f : (Source (2^n) w → Bool) → Bool},
      Circuit _ g f → Gap a (L n) (s n) f → (2*D-1)*2^n ≤ D*g) := by
  obtain ⟨i,h⟩ := asymptotic L s low high (4*D) (by omega)
  refine ⟨i,?_⟩
  intro n hn w g a f c v
  have k := h n hn c v
  rw [show 2*2^n*(4*D) = 4*(2*D*2^n) by ac_rfl,
      show g*(4*D) = 4*(D*g) by ac_rfl] at k
  rw [Nat.sub_mul,Nat.one_mul]
  omega

end Sparse.Lower
#print axioms Sparse.Lower.finiteLoss
#print axioms Sparse.Lower.ample
#print axioms Sparse.Lower.fixed
#print axioms Sparse.Lower.errorBound
#print axioms Sparse.Lower.asymptotic
#print axioms Sparse.Lower.indexing
#print axioms Sparse.Lower.leadingTwo
