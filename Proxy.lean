import Sensitivity

namespace Sparse.Name
open Sparse.Affine
variable {n : Nat} {β : Type}

def Fair (p : Law (Vec n)) := ∀ i f, p.M (fun x => f (toggle x i)) = p.M f

def Avoids (i : Fin n) (f : Vec n → β) := ∀ x, f (toggle x i) = f x

theorem balance {p : Law (Vec n)} (hp : Fair p) (i : Fin n) (f g : Vec n → Nat)
    (eq : ∀ x, f x + f (toggle x i) = g x + g (toggle x i)) :
    p.M f = p.M g := by
  have h := congrArg p.M (funext eq)
  simp only [p.add,hp i] at h
  omega

theorem twice (i : Fin n) (x : Vec n) : toggle (toggle x i) i = x := by
  funext j; by_cases e : j = i <;> simp [toggle,e]

structure Rename (n : Nat) where
  site : Fin n
  offset : Vec n → Bool
  fresh : Avoids site offset

def applyName (r : Rename n) (x : Vec n) := if r.offset x then toggle x r.site else x

theorem coordinate (r : Rename n) (x : Vec n) :
    applyName r x r.site = (x r.site ^^ r.offset x) := by
  cases e : r.offset x <;> simp [applyName,e,toggle]

theorem rotate {p : Law (Vec n)} (hp : Fair p) (r : Rename n) (f : Vec n → Nat) :
    p.M (fun x => f (applyName r x)) = p.M f := by
  apply balance hp r.site
  intro x
  simp only [applyName,r.fresh x,twice]
  cases r.offset x <;> simp [Nat.add_comm]

def run : List (Rename n) → Vec n → Vec n
  | [], x => x
  | r::rs, x => run rs (applyName r x)

theorem joint {p : Law (Vec n)} (hp : Fair p) (rs : List (Rename n)) (f : Vec n → Nat) :
    p.M (fun x => f (run rs x)) = p.M f := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact (rotate hp r (fun y => f (run rs y))).trans ih

def Mask := Bool → Bool
def flat (g : Mask) := decide (g false = g true)
def miss (g : Mask) (a : Bool) := (a ^^ g false) && (a ^^ g true)
def proxy (g : Mask) (a : Bool) := a ^^ g false

theorem unary (a b c z : Bool) :
    bit (proxy (fun i => if i then c else b) a ^^ z) ≤
      bit (a ^^ (if z then c else b)) + bit (decide (b = c)) ∧
    bit (miss (fun i => if i then c else b) a) ≤ bit (a ^^ (if z then c else b)) ∧
    bit (miss (fun i => if i then c else b) a) +
      bit (miss (fun i => if i then c else b) (!a)) = bit (decide (b = c)) := by
  revert a b c z
  decide

theorem maskFacts (g : Mask) (a z : Bool) :
    bit (proxy g a ^^ z) ≤ bit (a ^^ g z) + bit (flat g) ∧
    bit (miss g a) ≤ bit (a ^^ g z) ∧
    bit (miss g a) + bit (miss g (!a)) = bit (flat g) := by
  have h : (fun i : Bool => if i then g true else g false) = g := by
    funext i; cases i <;> rfl
  have k := unary a (g false) (g true) z
  rw [h] at k
  cases z <;> exact k

theorem infeasible {p : Law (Vec n)} (hp : Fair p) (i : Fin n)
    (g : Vec n → Mask) (fresh : Avoids i g) :
    p.M (fun x => bit (flat (g x))) = 2 * p.M (fun x => bit (miss (g x) (x i))) := by
  have eq : (fun x => bit (flat (g x))) =
      fun x => bit (miss (g x) (x i)) + bit (miss (g (toggle x i)) (toggle x i i)) := by
    funext x
    rw [fresh x,show toggle x i i = !(x i) by simp [toggle]]
    exact (maskFacts _ _ false).2.2.symm
  rw [eq,p.add,hp i (fun x => bit (miss (g x) (x i)))]
  omega

/-- Only raw events enter the comparison. The true wire z may
depend arbitrarily on the whole successful assignment and witness. -/
theorem error (p : Law (Vec n)) (hp : Fair p) (q : Law β) (raw : β → Vec n)
    (i : Fin n) (g : Vec n → Mask) (fresh : Avoids i g) (z : β → Bool) (e : Nat)
    (flatBound : q.M (fun b => bit (flat (g (raw b)))) ≤ p.M (fun x => bit (flat (g x))) + e)
    (missBound : p.M (fun x => bit (miss (g x) (x i))) ≤
      q.M (fun b => bit (miss (g (raw b)) (raw b i))) + e) :
    q.M (fun b => bit (proxy (g (raw b)) (raw b i) ^^ z b)) ≤
      3 * q.M (fun b => bit (raw b i ^^ g (raw b) (z b))) + 3 * e := by
  have a := q.mono (fun b => bit (proxy (g (raw b)) (raw b i) ^^ z b))
    (fun b => bit (raw b i ^^ g (raw b) (z b)) + bit (flat (g (raw b))))
    (fun b => (maskFacts _ _ _).1)
  have b := q.mono (fun b => bit (miss (g (raw b)) (raw b i)))
    (fun b => bit (raw b i ^^ g (raw b) (z b))) (fun b => (maskFacts _ _ _).2.1)
  rw [q.add] at a
  rw [infeasible hp i g fresh] at flatBound
  omega

def impossiblePair (g h : Mask) (a b : Bool) : Bool :=
  ((a ^^ g false) || (b ^^ h false)) && ((a ^^ g true) || (b ^^ h true))

theorem pairBits (g h : Mask) (a b z : Bool) :
    bit (impossiblePair g h a b) ≤ bit (a ^^ g z) + bit (b ^^ h z) ∧
    2 ≤ (bit (impossiblePair g h a b) + bit (impossiblePair g h (!a) b)) +
        (bit (impossiblePair g h a (!b)) + bit (impossiblePair g h (!a) (!b))) := by
  unfold impossiblePair
  cases z <;> revert a b <;> generalize g false = u <;> generalize g true = v <;>
    generalize h false = c <;> generalize h true = d <;> revert u v c d <;> decide

def paired (i j : Fin n) (g h : Vec n → Mask) (x : Vec n) :=
  bit (impossiblePair (g x) (h x) (x i) (x j))

theorem pairMass {p : Law (Vec n)} (hp : Fair p) (i j : Fin n) (ne : i ≠ j)
    (g h : Vec n → Mask) (gi : Avoids i g) (gj : Avoids j g)
    (hi : Avoids i h) (hj : Avoids j h) :
    mass p ≤ 2 * p.M (paired i j g h) := by
  let f := paired i j g h
  let u := fun x => f x + f (toggle x i)
  have bound : ∀ x, 2 ≤ u x + u (toggle x j) := by
    intro x
    simp only [u,f,paired,gi _,gj _,hi _,hj _]
    simpa [toggle,ne,Ne.symm ne] using (pairBits (g x) (h x) (x i) (x j) false).2
  have b := p.mono _ _ bound
  rw [constM,p.add,hp j u] at b
  have z : p.M u = p.M f + p.M f := by unfold u; rw [p.add,hp i f]
  change mass p ≤ 2*p.M f
  omega

theorem pairedError (p : Law (Vec n)) (hp : Fair p) (q : Law β) (raw : β → Vec n)
    (i j : Fin n) (ne : i ≠ j) (g h : Vec n → Mask)
    (gi : Avoids i g) (gj : Avoids j g) (hi : Avoids i h) (hj : Avoids j h)
    (z : β → Bool) (e : Nat)
    (compare : p.M (paired i j g h) ≤ q.M (fun b => paired i j g h (raw b)) + e) :
    mass p ≤ 2 * (q.M (fun b => bit (raw b i ^^ g (raw b) (z b))) +
      q.M (fun b => bit (raw b j ^^ h (raw b) (z b))) + e) := by
  have b := q.mono (fun b => paired i j g h (raw b))
    (fun b => bit (raw b i ^^ g (raw b) (z b)) + bit (raw b j ^^ h (raw b) (z b)))
    (fun b => (pairBits _ _ _ _ _).1)
  rw [q.add] at b
  have := pairMass hp i j ne g h gi gj hi hj
  omega

end Sparse.Name
#print axioms Sparse.Name.balance
#print axioms Sparse.Name.twice
#print axioms Sparse.Name.coordinate
#print axioms Sparse.Name.rotate
#print axioms Sparse.Name.joint
#print axioms Sparse.Name.unary
#print axioms Sparse.Name.maskFacts
#print axioms Sparse.Name.infeasible
#print axioms Sparse.Name.error
#print axioms Sparse.Name.pairBits
#print axioms Sparse.Name.pairMass
#print axioms Sparse.Name.pairedError
