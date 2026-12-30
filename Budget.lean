import Average

namespace Sparse.Affine
variable {n : Nat}

theorem supported (t : Form n) (f g : Trace → Nat)
    (h : ∀ s, Safe s → f s ≤ g s) : (law t).M f ≤ (law t).M g := by
  induction t generalizing f g with
  | var i => exact coin.mono _ _ (fun b => h (input b) ⟨Nat.le_refl _,Nat.le_refl _⟩)
  | inv t ih =>
    exact ih (fun x => f (neg x)) (fun x => g (neg x)) (fun x hx => h (neg x) hx)
  | sum a b ih jh =>
    simp only [law,cross]
    exact ih _ _ (fun x hx => jh _ _ (fun y hy => h _ (plusSafe hx hy)))
  | prod a b ih jh =>
    simp only [law,cross]
    exact ih _ _ (fun x hx => jh _ _ (fun y hy => h _ (timesSafe hx hy)))

theorem balance (t : Form n) (h : leaves t = 1) :
    mass (law t) = 2*(law t).M lo := by
  induction t with
  | var i => rfl
  | inv a ih =>
    have z (x : Trace) : lo (neg x) = hi x := by simp [lo,hi,neg]
    have b := splitMass (law a)
    have eq := ih h
    change mass (law a) = 2 * (law a).M (fun x => lo (neg x))
    simp only [z]; change mass (law a) = 2 * (law a).M hi; omega
  | sum a b | prod a b =>
    have := pos a
    have := pos b
    simp only [leaves] at h
    omega

theorem reserve (a b : Form n) :
    mass (law a) * (law b).M liveBit ≤
      mass (law a) * ((law b).M lo * leaves a) + (law a).M lo * (law b).M Trace.sens := by
  have k := liveBound b
  rcases Nat.eq_or_lt_of_le (pos a) with e | e
  · have s := supported b liveBit Trace.sens (fun _ h => h.1)
    rw [balance a e.symm, ← e, Nat.mul_one]
    have p := Nat.mul_le_mul_left ((law a).M lo) k
    have q := Nat.mul_le_mul_left ((law a).M lo) s
    simp only [Nat.mul_assoc, Nat.mul_left_comm ((law a).M lo) 2] at p ⊢
    omega
  · have t := Nat.mul_le_mul_left ((law b).M lo) (show 2 ≤ leaves a from e)
    rw [Nat.mul_comm _ 2] at t
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans k t)) (Nat.le_add_right _ _)

def charge (p : Law Trace) := p.M Trace.cost + p.M Trace.sens

theorem timesCharge (p q : Law Trace) :
    charge (cross p q times) = charge p * q.M hi +
      mass p * (q.M Trace.cost + q.M liveBit) + p.M hi * q.M Trace.sens := by
  have eq (a b : Trace) : (times a b).sens = a.sens * hi b + hi a * b.sens :=
    congrArg (a.sens * hi b + ·) (Nat.mul_comm b.sens (hi a))
  have cost (a b : Trace) : (times a b).cost = a.cost * hi b + b.cost + liveBit b := rfl
  simp only [charge,cross,eq,cost,q.add,leftScale q,p.add,p.scale,constM p,Nat.add_mul,Nat.mul_add]
  omega

theorem plusCharge (p q : Law Trace) :
    charge (cross p q plus) = charge p * mass q + mass p * charge q := by
  simp only [charge,cross,plus,q.add,p.add,constM q,constM p,leftScale p,Nat.add_mul,Nat.mul_add]
  rw [Nat.mul_comm (mass q) (p.M Trace.cost),Nat.mul_comm (mass q) (p.M Trace.sens)]
  omega

theorem mulBound (a b : Form n)
    (ha : charge (law a) ≤ mass (law a) * leaves a)
    (hb : charge (law b) ≤ mass (law b) * leaves b) :
    charge (cross (law a) (law b) times) ≤
      mass (law a) * mass (law b) * (leaves a + leaves b) := by
  have s := reserve a b
  have ha' := Nat.mul_le_mul_right ((law b).M hi) ha
  have hb' := Nat.mul_le_mul_left (mass (law a)) hb
  have x := congrArg (fun v => mass (law a) * v * leaves a) (splitMass (law b))
  have y := congrArg (fun v => v * (law b).M Trace.sens) (splitMass (law a))
  rw [timesCharge]
  unfold charge at hb'
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,
    Nat.mul_comm (leaves a) ((law b).M hi)] at ha' hb' x y s ⊢
  omega

theorem expected (t : Form n) : charge (law t) ≤ mass (law t) * leaves t := by
  induction t with
  | var i => exact Nat.le_refl _
  | inv t ih => exact ih
  | prod a b ha hb => rw [law,leaves,crossMass]; exact mulBound a b ha hb
  | sum a b ha hb =>
    rw [law,leaves,crossMass,plusCharge,Nat.mul_add]
    apply Nat.add_le_add
    · rw [Nat.mul_assoc, Nat.mul_comm (mass (law b)), ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ ha
    · rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hb

end Sparse.Affine
#print axioms Sparse.Affine.supported
#print axioms Sparse.Affine.balance
#print axioms Sparse.Affine.reserve
#print axioms Sparse.Affine.timesCharge
#print axioms Sparse.Affine.plusCharge
#print axioms Sparse.Affine.mulBound
#print axioms Sparse.Affine.expected

