import Affine
import LiveResidual

namespace Sparse.Affine
variable {n : Nat}

structure Trace where
  v : Bool
  live : Bool
  cost : Nat
  sens : Nat

def input (b : Bool) : Trace := ⟨b,true,0,1⟩
def neg (a : Trace) : Trace := {a with v := !a.v}
def plus (a b : Trace) : Trace :=
  ⟨a.v ^^ b.v,a.live || b.live,a.cost + b.cost,a.sens+b.sens⟩

/-- Fix the right operand. Drop all left guards when it blocks.
When only the left operand blocks, switch to its guards instead. -/
def times (a b : Trace) : Trace :=
  ⟨a.v && b.v, a.v && b.v && (a.live || b.live),
    a.cost * bit b.v + b.cost + bit b.live,
    a.sens * bit b.v + b.sens * bit a.v⟩

def Safe (a : Trace) := bit a.live ≤ a.sens ∧ 1 ≤ a.cost + bit a.live

theorem plusSafe {a b} (ha : Safe a) (hb : Safe b) : Safe (plus a b) := by
  unfold Safe at *
  simp only [plus]
  cases h : a.live <;> cases k : b.live <;> simp [h,k,bit] at * <;> omega

theorem timesSafe {a b} (ha : Safe a) (hb : Safe b) : Safe (times a b) := by
  have p := (plusSafe ha hb).1
  have q := hb.2
  simp only [plus] at p
  unfold Safe times
  cases h : a.v <;> cases k : b.v <;> simp [bit] at p q ⊢ <;> omega

inductive Form (n : Nat) where
  | var (i : Fin n)
  | inv (t : Form n)
  | sum (a b : Form n)
  | prod (a b : Form n)

def run (x : Vec n) : Form n → Trace
  | .var i => input (x i)
  | .inv t => neg (run x t)
  | .sum a b => plus (run x a) (run x b)
  | .prod a b => times (run x a) (run x b)

def val (t : Form n) : Fn n := fun x _ => (run x t).v

theorem safe (t : Form n) (x : Vec n) : Safe (run x t) := by
  induction t with
  | var i => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | inv t ih => exact ih
  | sum _ _ ih jh => exact plusSafe ih jh
  | prod _ _ ih jh => exact timesSafe ih jh

theorem invert {x : Vec n} {f : Fn n} {e l} (c : Cert x f e l) :
    Cert x (fun y u => !(f y u)) e l := by
  obtain ⟨rs,r,h,p,d⟩ := c
  refine ⟨rs,add r (con true),h,?_,?_⟩
  · intro y hy u
    simp [add,con,p y hy u]
  · intro z y
    simp [add,con,d z y]

theorem relax {x : Vec n} {f : Fn n} {e l b} (c : Cert x f e l)
    (h : b = false → l = false) : Cert x f e b := by
  obtain ⟨rs,r,k,p,d⟩ := c
  exact ⟨rs,r,k,p,fun z => d (h z)⟩

theorem blockRight {x : Vec n} {g : Fn n} {a b}
    (d : Cert x g a b) (z : g x false = false) (f : Fn n) :
    Cert x (fun y u => f y u && g y u) (a+bit b) false := by
  have h := blocked d z f
  simpa only [Bool.and_comm] using h

theorem multCert {x : Vec n} {f g : Fn n} {a b : Trace}
    (c : Cert x f a.cost a.live) (d : Cert x g b.cost b.live)
    (af : f x false = a.v) (bg : g x false = b.v) (sb : Safe b) :
    Cert x (fun y u => f y u && g y u) (times a b).cost (times a b).live := by
  cases hb : b.v with
  | false =>
    simpa [times,hb,bit] using blockRight d (bg.trans hb) f
  | true =>
    cases ha : a.v with
    | false =>
      have bound : a.cost+bit a.live ≤ (times a b).cost := by
        have := sb.2
        simp [times,hb,bit] at *
        split <;> omega
      simpa only [times,ha,Bool.false_and] using widen (blocked c (af.trans ha) g) bound
    | true =>
      have k := transmit c d (bg.trans hb)
      have y := relax (b := a.live || b.live) k (by simp; intros; assumption)
      simpa [times,ha,hb,bit] using y

/-- Applies also with repeated labels. Independence is needed only for averaging. -/
theorem sound (t : Form n) (x : Vec n) :
    Cert x (val t) (run x t).cost (run x t).live := by
  induction t with
  | var i => exact ⟨[],lit i,Nat.le_refl _,fun _ _ _ => rfl,by simp [run,input]⟩
  | inv t ih => exact invert ih
  | sum a b ha hb => exact parity ha hb
  | prod a b ha hb =>
    exact multCert (a := run x a) (b := run x b) ha hb rfl rfl (safe _ _)

/-- Counterexample to AND-of-live-flags on passing products in 422.
At (x,y,z)=(1,0,0) the right operand is locked by fixing z=0.
The left operand remains live. The output can still change. -/
theorem counterexample :
    ∃ x y : Vec 3, Holds x [lit 2] y ∧
      (run x (.inv (.prod (.var 1) (.var 2)))).live = false ∧
      (run x (.inv (.prod (.var 1) (.var 2)))).v = true ∧
      (run x (.var 0)).v = true ∧
      (run x (.prod (.var 0) (.inv (.prod (.var 1) (.var 2))))).v ≠
      (run y (.prod (.var 0) (.inv (.prod (.var 1) (.var 2))))).v := by
  refine ⟨fun i => decide (i = 0),fun _ => false,?_,rfl,rfl,rfl,by decide⟩
  intro r hr
  have eq : r = lit 2 := by simpa using hr
  rw [eq]; rfl

end Sparse.Affine
#print axioms Sparse.Affine.plusSafe
#print axioms Sparse.Affine.timesSafe
#print axioms Sparse.Affine.safe
#print axioms Sparse.Affine.invert
#print axioms Sparse.Affine.relax
#print axioms Sparse.Affine.blockRight
#print axioms Sparse.Affine.multCert
#print axioms Sparse.Affine.sound
#print axioms Sparse.Affine.counterexample

