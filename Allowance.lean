import Hole

namespace Sparse.Affine
variable {n : Nat}

def width : Piece n → Nat
  | .start _ _ b => leaves b
  | .inv a => width a
  | .sum a b | .prod a b => width a + leaves b

theorem nonempty (a : Piece n) : 1 ≤ width a := by
  induction a with
  | start _ _ b => exact pos b
  | inv a h => exact h
  | sum a b h | prod a b h => simp only [width]; omega

def dist (up : Bool) : Piece n → Law Price
  | .start _ _ b => image (law b) beginAt
  | .inv a => dist up a
  | .sum a b => cross (dist up a) (law b) addAt
  | .prod a b => cross (dist up a) (law b) (mulAt up)

def bill (p : Law Price) := p.M Price.net + p.M Price.upperSens

theorem singleton (a : Piece n) (up : Bool) (h : width a = 1) :
    bill (dist up a) ≤ mass (dist up a) := by
  induction a with
  | start g s b =>
    have z := expected b
    change leaves b = 1 at h
    rw [h,Nat.mul_one] at z
    exact z
  | inv a ih => exact ih h
  | sum a b | prod a b =>
    have := nonempty a
    have := pos b
    simp only [width] at h
    omega

theorem addBill (p : Law Price) (q : Law Trace) :
    bill (cross p q addAt) = bill p * mass q + mass p * charge q := by
  simp only [bill,charge,cross,addAt,q.add,p.add,constM q,constM p,leftScale p,Nat.add_mul,Nat.mul_add]
  rw [Nat.mul_comm (mass q) (p.M Price.net),Nat.mul_comm (mass q) (p.M Price.upperSens)]
  omega

def debit (up : Bool) (s : Trace) := s.cost + bit s.live - bit (up && !s.v)

theorem repay (b : Form n) (up : Bool) :
    (law b).M (debit up) + (law b).M lo * bit up =
      (law b).M Trace.cost + (law b).M liveBit := by
  rw [← Law.scale,← Law.add,← Law.add]
  have eq (s : Trace) (h : Safe s) : debit up s + lo s * bit up = s.cost + liveBit s := by
    have w := h.2
    cases up <;> cases z : s.v <;> simp [debit,lo,liveBit,z,bit] at * <;> omega
  exact Nat.le_antisymm (supported b _ _ (fun s hs => Nat.le_of_eq (eq s hs)))
    (supported b _ _ (fun s hs => Nat.le_of_eq (eq s hs).symm))

theorem mulBill (p : Law Price) (b : Form n) (up : Bool) :
    bill (cross p (law b) (mulAt up)) + mass p * ((law b).M lo * bit up) =
      bill p * (law b).M hi + mass p * (charge (law b) + (law b).M liveBit) := by
  have a (x : Price) (y : Trace) : (mulAt up x y).net = x.net * hi y + debit up y := rfl
  have c (x : Price) (y : Trace) : (mulAt up x y).upperSens = x.upperSens * hi y + y.sens := rfl
  have r := congrArg (fun v => mass p * v) (repay b up)
  simp only [bill,charge,cross,a,c,Law.add,leftScale (law b),p.scale,constM p,
    Nat.add_mul,Nat.mul_add] at r ⊢
  omega

theorem liveSmall (b : Form n) : 2*(law b).M liveBit ≤ 2*(law b).M lo + mass (law b) := by
  have h := (law b).mono liveBit (fun _ => 1)
    (by intro s; simp [liveBit,bit]; split <;> decide)
  change (law b).M liveBit ≤ mass (law b) at h
  have := liveBound b
  omega

/-- Integer version of the expected cost argument. L is live mass,
F failure mass, H pass mass. The half-unit reserve is r. -/
theorem allowance (A B E L H F m n C T u r : Nat)
    (ha : 2*E ≤ A*(2*m+r)) (hb : C ≤ B*n)
    (eq : T + A*(F*u) = E*H + A*(C+L))
    (split : F+H=B) (live : L ≤ 2*F) (small : 2*L ≤ 2*F+B)
    (one : m=1 → E ≤ A) (size : 1 ≤ m) (mode : u+r=1) :
    2*T ≤ A*B*(2*(m+n)+r) := by
  have cost := Nat.mul_le_mul_left A hb
  have main : 2*(E*H + A*L) ≤ A*B*(2*m+r) + 2*(A*(F*u)) := by
    by_cases k : m=1 ∧ u=0
    · have rr : r=1 := by omega
      have e := Nat.mul_le_mul_right H (one k.1)
      have h := Nat.mul_le_mul_left A small
      rw [k.1, k.2, rr]
      subst B
      simp only [Nat.mul_add,Nat.mul_zero,Nat.mul_one,Nat.mul_left_comm A 2] at h ⊢
      omega
    · have p := Nat.mul_le_mul_right H ha
      have y := Nat.mul_le_mul_left A
        (show L ≤ F*m + F*u by
          have v := Nat.mul_le_mul_left F (show 2 ≤ m+u by omega)
          rw [Nat.mul_add,Nat.mul_comm F 2] at v
          omega)
      subst B
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm A 2,
        Nat.mul_left_comm F 2,Nat.mul_left_comm H 2,Nat.mul_comm m H,Nat.mul_comm r H] at p y ⊢
      omega
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm A 2,Nat.mul_left_comm B 2] at cost main eq ⊢
  omega


theorem sumAllowance (A B E C m n r : Nat)
    (ha : 2*E ≤ A*(2*m+r)) (hb : C ≤ B*n) :
    2*(E*B+A*C) ≤ A*B*(2*(m+n)+r) := by
  have e := Nat.mul_le_mul_right B ha
  have c := Nat.mul_le_mul_left A hb
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm m B,Nat.mul_comm r B,
    Nat.mul_left_comm A 2,Nat.mul_left_comm B 2] at e c ⊢
  omega

theorem adaptive (a : Piece n) (up : Bool) :
    2 * bill (dist up a) ≤ mass (dist up a) * (2 * width a + bit (!up)) := by
  induction a with
  | start g s b =>
    change 2 * charge (law b) ≤ mass (law b) * (2 * leaves b + bit (!up))
    have h := expected b
    rw [Nat.mul_add, Nat.mul_left_comm (mass (law b)) 2]
    omega
  | inv a ih => exact ih
  | sum a b ih =>
    rw [dist,addBill,crossMass,width]
    exact sumAllowance _ _ _ _ _ _ _ ih (expected b)
  | prod a b ih =>
    rw [dist,crossMass,width]
    exact allowance _ _ _ _ _ _ _ _ _ _ _ _ ih (expected b)
      (mulBill _ b up) (splitMass _) (liveBound b) (liveSmall b)
      (singleton a up) (nonempty a) (by cases up <;> rfl)

end Sparse.Affine
#print axioms Sparse.Affine.nonempty
#print axioms Sparse.Affine.singleton
#print axioms Sparse.Affine.addBill
#print axioms Sparse.Affine.repay
#print axioms Sparse.Affine.mulBill
#print axioms Sparse.Affine.liveSmall
#print axioms Sparse.Affine.allowance

#print axioms Sparse.Affine.sumAllowance
#print axioms Sparse.Affine.adaptive

