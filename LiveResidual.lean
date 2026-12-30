import Init

namespace Research.LiveResidual

/-- Counts for disjoint input blocks. A lock indicates a constant
residual after the pointwise guards, even if the original function varies. -/
structure Counts where
  lo : Nat
  hi : Nat
  lockLo : Nat
  lockHi : Nat

def good (a : Counts) : Prop :=
  a.lo ≤ a.hi + a.lockLo ∧ a.hi ≤ a.lo + a.lockHi

def flip (a : Counts) : Counts := ⟨a.hi,a.lo,a.lockHi,a.lockLo⟩

def parity (a b : Counts) : Counts :=
  ⟨a.lo*b.lo + a.hi*b.hi, a.lo*b.hi + a.hi*b.lo,
   a.lockLo*b.lockLo + a.lockHi*b.lockHi,
   a.lockLo*b.lockHi + a.lockHi*b.lockLo⟩

def product (a b : Counts) : Counts :=
  let f := a.lo*b.lo + a.hi*b.lo + a.lo*b.hi
  let t := a.hi*b.hi
  -- On a pass the residual is locked only if BOTH children are locked.
  ⟨f, t, f, a.lockHi*b.lockHi⟩

theorem diagonal (a b : Counts) (ha : good a) (hb : good b) :
    (parity a b).lo ≤ (parity a b).hi + (parity a b).lockLo := by
  unfold good at *
  simp only [parity]
  rcases Nat.le_total b.lo b.hi with h | h
  · obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le h
    have z := Nat.mul_le_mul ha.2 (Nat.le_refl d)
    have y := Nat.mul_le_mul (Nat.le_refl a.lockHi) (show d ≤ b.lockHi by omega)
    simp only [e, Nat.mul_add, Nat.add_mul] at z ⊢
    omega
  · obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le h
    have z := Nat.mul_le_mul ha.1 (Nat.le_refl d)
    have y := Nat.mul_le_mul (Nat.le_refl a.lockLo) (show d ≤ b.lockLo by omega)
    simp only [e, Nat.mul_add, Nat.add_mul] at z ⊢
    omega

theorem passMass (a b : Counts) (ha : good a) (hb : good b) :
    (product a b).hi ≤ (product a b).lo + (product a b).lockHi := by
  have h := Nat.mul_le_mul (Nat.le_refl (min a.lockHi a.hi)) hb.2
  have k := Nat.mul_le_mul (show a.hi ≤ a.lo + min a.lockHi a.hi from by
    have := ha.2; omega) (Nat.le_refl b.hi)
  have p := Nat.mul_le_mul (Nat.min_le_left a.lockHi a.hi) (Nat.le_refl b.lockHi)
  have q := Nat.mul_le_mul (Nat.min_le_right a.lockHi a.hi) (Nat.le_refl b.lo)
  simp only [product, Nat.mul_add, Nat.add_mul] at h k ⊢
  omega

inductive Tree where
  | bit
  | neg (a : Tree)
  | xor (a b : Tree)
  | mul (a b : Tree)

def stats : Tree → Counts
  | .bit => ⟨1,1,0,0⟩
  | .neg a => flip (stats a)
  | .xor a b => parity (stats a) (stats b)
  | .mul a b => product (stats a) (stats b)

theorem invariant (t : Tree) : good (stats t) := by
  induction t with
  | bit => unfold good; decide
  | neg a ha => exact ⟨ha.2,ha.1⟩
  | xor a b ha hb =>
    exact ⟨diagonal _ _ ha hb, diagonal (stats a) (flip (stats b)) ha ⟨hb.2,hb.1⟩⟩
  | mul a b ha hb =>
    exact ⟨Nat.le_add_left _ _, passMass _ _ ha hb⟩

theorem live (t : Tree) :
    let a := stats t
    a.hi - a.lockHi ≤ a.lo ∧
    (a.hi - a.lockHi) + (a.lo - a.lockLo) ≤ 2*a.lo := by
  have h := invariant t
  unfold good at h
  dsimp
  omega

/-- Failure costs the degree of the remaining factor only when live. -/
theorem fail (c d : Nat) : c+d ≤ c+(d-1)+min 1 d := by omega

theorem pass (c d a b : Nat) :
    c+a+(d+b-1) ≤ c+(d-1)+(a+(b-1))+min 1 b := by omega

/-- B has f failures out of n assignments. X is the sum of A's
sensitivities over m assignments and E its budget sum. -/
theorem credit (f n m X E N : Nat) (bound : E+m ≤ N)
    (old : E+X ≤ N) (prob : f ≤ n) :
    n*E + (n-f)*X + f*m ≤ n*N := by
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le prob
  have a := Nat.mul_le_mul (Nat.le_refl f) bound
  have b := Nat.mul_le_mul (Nat.le_refl d) old
  simp only [e, Nat.add_sub_cancel_left, Nat.add_mul, Nat.mul_add] at a b ⊢
  omega

theorem forest (v i pieces f paid slots err : Nat)
    (support : v ≤ i+pieces+paid+err)
    (cost : 2*paid ≤ 2*f+slots+err)
    (blind : i+f ≤ pieces+err)
    (split : pieces ≤ 2*slots+err) :
    6*v ≤ 27*slots+27*err := by omega

theorem prices (r u : Nat) (fan : 2 ≤ r) (uses : u ≤ r) :
    28 + 60*(r-1) ≤ 82*(r-1)+6 ∧
    60*r ≤ 82*(r-1)+38 ∧
    (5 ≤ r+u → 28 + 60*(r-u) + 38*u ≤ 82*(r-1)) ∧
    (9 ≤ r → 60*(r-u+1) + 56 + 38*u ≤ 82*(r-1)) ∧
    60*(r-u) + 28 + 38*u ≤ 82*r := by omega

theorem joins (none one both consumed joined : Nat)
    (half : one ≤ 2*joined) :
    81*none + 92*one + 76*both + 82*consumed ≤
      82*(none+one+both+consumed) + 54*joined := by omega

theorem total (m G D X P V Y Q S W e : Nat)
    (slots : 2*m+S+Q ≤ G+X+e)
    (inputs : m ≤ X+D+Q+e)
    (partition : X ≤ P+V+Y+e)
    (prices : 27*W+88*Y+82*P+88*V ≤ 82*S+e)
    (low : 6*(D+P) ≤ 27*W+e) :
    85*m+38*Q ≤ 41*G+90*e := by omega

end Research.LiveResidual
#print axioms Research.LiveResidual.diagonal
#print axioms Research.LiveResidual.invariant
#print axioms Research.LiveResidual.live
#print axioms Research.LiveResidual.fail
#print axioms Research.LiveResidual.pass
#print axioms Research.LiveResidual.credit
#print axioms Research.LiveResidual.forest
#print axioms Research.LiveResidual.prices
#print axioms Research.LiveResidual.joins
#print axioms Research.LiveResidual.total

#print axioms Research.LiveResidual.passMass
