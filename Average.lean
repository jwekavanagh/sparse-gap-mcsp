import Trace
namespace Sparse.Affine

/-- Unnormalized finite sums. Only concrete laws built from fair coins,
maps and independent products are used below. -/
structure Law (α : Type) where
  M : (α → Nat) → Nat
  add : ∀ f g, M (fun x => f x + g x) = M f + M g
  scale : ∀ f k, M (fun x => f x * k) = M f * k
  mono : ∀ f g, (∀ x, f x ≤ g x) → M f ≤ M g

variable {α β γ : Type} {n : Nat}
def coin : Law Bool where
  M f := f false + f true
  add := by intros; dsimp only; omega
  scale := by intros; rw [Nat.add_mul]
  mono := by intro f g h; exact Nat.add_le_add (h _) (h _)

def image (p : Law α) (f : α → β) : Law β where
  M h := p.M (fun x => h (f x))
  add g h := p.add (fun x => g (f x)) (fun x => h (f x))
  scale g k := p.scale (fun x => g (f x)) k
  mono _ _ w := p.mono _ _ (fun x => w (f x))

def cross (p : Law α) (q : Law β) (f : α → β → γ) : Law γ where
  M h := p.M (fun x => q.M (fun y => h (f x y)))
  add g h := by simp only [q.add,p.add]
  scale g k := by simp only [q.scale,p.scale]
  mono _ _ w := p.mono _ _ (fun x => q.mono _ _ (fun y => w (f x y)))

def mass (p : Law α) := p.M (fun _ => 1)
theorem constM (p : Law α) (k : Nat) : p.M (fun _ => k) = mass p * k := by
  simpa [mass] using p.scale (fun _ => 1) k

theorem leftScale (p : Law α) (k : Nat) (f : α → Nat) :
    p.M (fun x => k * f x) = k * p.M f := by
  simp only [Nat.mul_comm k, p.scale]

theorem crossMass (p : Law α) (q : Law β) (f : α → β → γ) :
    mass (cross p q f) = mass p * mass q := constM p (mass q)

def leaves : Form n → Nat
  | .var _ => 1
  | .inv t => leaves t
  | .sum a b | .prod a b => leaves a + leaves b

theorem pos (t : Form n) : 1 ≤ leaves t := by
  induction t <;> simp only [leaves] <;> omega

/-- Evaluate with a fresh fair coin at each occurrence. -/
def law : Form n → Law Trace
  | .var _ => image coin input
  | .inv t => image (law t) neg
  | .sum a b => cross (law a) (law b) plus
  | .prod a b => cross (law a) (law b) times

def shape : Form n → Research.LiveResidual.Tree
  | .var _ => .bit
  | .inv t => .neg (shape t)
  | .sum a b => .xor (shape a) (shape b)
  | .prod a b => .mul (shape a) (shape b)

def lo (s : Trace) := bit (!s.v)
def hi (s : Trace) := bit s.v
def lc (s : Trace) := bit (!s.v && !s.live)
def hc (s : Trace) := bit (s.v && !s.live)
def liveBit (s : Trace) := bit s.live

open Research.LiveResidual (Counts stats flip product)
def tally (p : Law Trace) : Counts := ⟨p.M lo,p.M hi,p.M lc,p.M hc⟩

theorem xorTally (p q : Law Trace) :
    tally (cross p q plus) = Research.LiveResidual.parity (tally p) (tally q) := by
  have a (x y : Trace) : lo (plus x y) = lo x * lo y + hi x * hi y := by
    simp only [lo,hi,plus]; cases x.v <;> cases y.v <;> rfl
  have b (x y : Trace) : hi (plus x y) = lo x * hi y + hi x * lo y := by
    simp only [lo,hi,plus]; cases x.v <;> cases y.v <;> rfl
  have c (x y : Trace) : lc (plus x y) = lc x * lc y + hc x * hc y := by
    simp only [lc,hc,plus]; cases x.v <;> cases y.v <;> cases x.live <;> cases y.live <;> rfl
  have d (x y : Trace) : hc (plus x y) = lc x * hc y + hc x * lc y := by
    simp only [lc,hc,plus]; cases x.v <;> cases y.v <;> cases x.live <;> cases y.live <;> rfl
  simp only [tally,cross,Research.LiveResidual.parity,a,b,c,d,q.add,p.add,
    leftScale q,p.scale]

theorem mulTally (p q : Law Trace) :
    tally (cross p q times) = product (tally p) (tally q) := by
  have a (x y : Trace) : lo (times x y) = lo x * lo y + hi x * lo y + lo x * hi y := by
    simp only [lo,hi,times]; cases x.v <;> cases y.v <;> rfl
  have b (x y : Trace) : hi (times x y) = hi x * hi y := by
    simp only [hi,times]; cases x.v <;> cases y.v <;> rfl
  have c (x y : Trace) : lc (times x y) = lo (times x y) := by
    simp only [lc,lo,times]; cases x.v <;> cases y.v <;> cases x.live <;> cases y.live <;> rfl
  have d (x y : Trace) : hc (times x y) = hc x * hc y := by
    simp only [hc,times]; cases x.v <;> cases y.v <;> cases x.live <;> cases y.live <;> rfl
  simp only [tally,cross,product,a,b,c,d,q.add,p.add,leftScale q,p.scale]

theorem correspondence (t : Form n) : tally (law t) = stats (shape t) := by
  induction t with
  | var i => rfl
  | inv t ih =>
    have a (x : Trace) : lo (neg x) = hi x := by simp [lo,hi,neg]
    have b (x : Trace) : lc (neg x) = hc x := by simp [lc,hc,neg]
    simp only [law,shape,stats,← ih,tally,image,Research.LiveResidual.flip,a,b]
    rfl
  | sum a b ha hb => simp only [law,shape,stats,xorTally,ha,hb]
  | prod a b ha hb => simp only [law,shape,stats,mulTally,ha,hb]

theorem splitMass (p : Law Trace) : p.M lo + p.M hi = mass p := by
  have e : (fun x => lo x + hi x) = (fun _ => 1) := by
    funext x; simp only [lo,hi]; cases x.v <;> rfl
  rw [← p.add,e]; rfl

theorem liveBound (t : Form n) : (law t).M liveBit ≤ 2 * (law t).M lo := by
  have h := Research.LiveResidual.invariant (shape t)
  rw [← correspondence] at h
  have a := h.2
  simp only [tally] at a
  have e : (fun x => liveBit x + hc x + lc x) = (fun _ => 1) := by
    funext x; simp only [liveBit,lc,hc]; cases x.v <;> cases x.live <;> rfl
  have b := splitMass (law t)
  unfold mass at b
  rw [← e, Law.add, Law.add] at b
  omega

end Sparse.Affine
#print axioms Sparse.Affine.constM
#print axioms Sparse.Affine.leftScale
#print axioms Sparse.Affine.crossMass
#print axioms Sparse.Affine.pos
#print axioms Sparse.Affine.xorTally
#print axioms Sparse.Affine.mulTally
#print axioms Sparse.Affine.correspondence
#print axioms Sparse.Affine.splitMass
#print axioms Sparse.Affine.liveBound

