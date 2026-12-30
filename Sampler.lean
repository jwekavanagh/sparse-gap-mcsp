import Union
import Rounds

namespace Sparse.Inner
open Sparse.Affine
open scoped Classical
variable {m n b : Nat} {α : Type}

def scale (k : Nat) (p : Law α) : Law α where
  M f := k * p.M f
  add f g := by rw [p.add,Nat.mul_add]
  scale f j := by rw [p.scale,Nat.mul_assoc]
  mono f g h := Nat.mul_le_mul_left _ (p.mono f g h)

theorem scaleMass (k : Nat) (p : Law α) : mass (scale k p) = k * mass p := rfl

theorem scaleFair (k : Nat) (p : Law (Vec m)) (h : Name.Fair p) :
    Name.Fair (scale k p) := by
  intro i f; simp only [scale,h i f]

theorem eventCap (p : Law α) (f : α → Bool) : p.M (fun x => bit (f x)) ≤ mass p :=
  p.mono _ _ (fun x => by cases f x <;> decide)

noncomputable def tables (n b : Nat) := Affine.cross (seeds n b) (lookups b) Prod.mk
noncomputable def readTable (a : Index m n) (q : Nat) (y : Seed n b × Table b) :=
  sample a q y.1 y.2

noncomputable def reference (m n b : Nat) :=
  scale (2^b * mass (tables n b)) (Name.uniform m)
noncomputable def sampled (m n b : Nat) :=
  scale (2^b * mass (Name.uniform m)) (tables n b)
noncomputable def deviation (m n b q d : Nat) :=
  pairs d * pairError n b q * (mass (lookups b) * mass (Name.uniform m))

theorem sameScale (m n b : Nat) : mass (reference m n b) = mass (sampled m n b) := by
  simp only [reference,sampled,scaleMass]; ac_rfl

theorem sampledPos (m n b : Nat) (h : 0 < n) : 0 < mass (sampled m n b) := by
  rw [sampled,scaleMass,tables,crossMass,massSeeds,Name.sizeUniform,lookups,
    massRandom,massRandom]
  repeat first | apply Nat.mul_pos | exact h | exact Nat.pow_pos (by decide)

theorem relative (m n b q d : Nat) :
    deviation m n b q d * (n*2^b) = mass (sampled m n b) * (pairs d * (n+q*2^b)) := by
  rw [deviation,sampled,scaleMass,tables,crossMass,massSeeds,pairError]
  ac_rfl

theorem conditional (a : Index m n) (q : Nat) (s : List (Fin m)) (f : Vec m → Bool)
    (loc : Local s f) (w : Seed n b) :
    let u := Name.uniform m
    let t := lookups b
    let A := mass t * u.M (fun x => bit (f x))
    let B := mass u * t.M (fun z => bit (f (sample a q w z)))
    let E := conflicts a q w s * (mass t * mass u)
    A ≤ B + E ∧ B ≤ A + E := by
  dsimp only
  by_cases h : conflicts a q w s = 0
  · have z := restricted a q w s (unique a q s w h) (fun x => bit (f x))
      (fun x y k => congrArg bit (loc x y k))
    rw [z]; omega
  · have k := Nat.mul_le_mul_right (mass (lookups b)*mass (Name.uniform m))
      (show 1 ≤ conflicts a q w s by omega)
    rw [Nat.one_mul] at k
    have u := Nat.mul_le_mul_left (mass (lookups b)) (eventCap (Name.uniform m) f)
    have v := Nat.mul_le_mul_left (mass (Name.uniform m))
      (eventCap (lookups b) (fun z => f (sample a q w z)))
    rw [Nat.mul_comm (mass (Name.uniform m)) (mass (lookups b))] at v
    omega

theorem localUniform (a : Index m n) (q b d : Nat) :
    Name.Close (reference m n b) (sampled m n b) (readTable a q) d
      (deviation m n b q d) := by
  intro s size f loc
  let p := seeds n b
  let t := lookups b
  let u := Name.uniform m
  let A := fun _ : Seed n b => mass t * u.M (fun x => bit (f x))
  let B := fun w : Seed n b => mass u * t.M (fun z => bit (f (sample a q w z)))
  let E := fun w : Seed n b => conflicts a q w s * (mass t * mass u)
  have l := Nat.mul_le_mul_left (2^b)
    (p.mono A (fun w => B w + E w) (fun w => (conditional a q s f loc w).1))
  have r := Nat.mul_le_mul_left (2^b)
    (p.mono B (fun w => A w + E w) (fun w => (conditional a q s f loc w).2))
  have ea : 2^b * p.M A = (reference m n b).M (fun x => bit (f x)) := by
    unfold A reference
    rw [constM]
    change _ = 2^b * mass (Affine.cross p t Prod.mk) * u.M (fun x => bit (f x))
    rw [crossMass]; ac_rfl
  have eb : 2^b * p.M B = (sampled m n b).M (fun y => bit (f (readTable a q y))) := by
    unfold B
    rw [leftScale,← Nat.mul_assoc]; rfl
  have ee : 2^b * p.M E ≤ deviation m n b q d := by
    unfold E
    rw [p.scale,← Nat.mul_assoc,Nat.mul_comm (2^b)]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (unionBound a q s b)
      (Nat.mul_le_mul_right _ (pairsMono size)))
  rw [p.add,Nat.mul_add,ea,eb] at l r
  omega

def reserve (b : Nat) := b * 2^b + 3*(2^b-1)
def omitCountFor (n L b : Nat) := n + reserve b - L

theorem cheapSample {L : Nat} (h : reserve b ≤ L) (w : Seed n b × Table b) :
    Small L (fun x => w.2 (key (omitCountFor n L b) w.1 x)) := by
  obtain ⟨g,c,u,a,e⟩ := hashSize (retained (omitCountFor n L b) w.1.1) (asCol w.1.2) w.2
  rw [retainSize] at c
  unfold omitCountFor reserve at c
  unfold reserve at h
  exact ⟨g,by omega,u,a,e⟩

theorem yesLaw {L s w : Nat} {a : Index m n} {f : (Source m w → Bool) → Bool}
    (v : Gap a L s f) (h : reserve b ≤ L) (pos : 0 < n) (d : Nat) :
    let q := omitCountFor n L b
    let p := reference m n b
    let r := sampled m n b
    let err := deviation m n b q d
    Name.Fair p ∧ mass p = mass r ∧ 0 < mass r ∧
    (∀ y : Seed n b × Table b, Accept f (readTable a q y)) ∧
    Name.Close p r (readTable a q) d err ∧
    err * (n * 2^b) = mass r * (pairs d * (n+q*2^b)) :=
  ⟨scaleFair _ _ (Name.fairUniform m),sameScale _ _ _,sampledPos _ _ _ pos,
    fun y => v.yes _ (cheapSample h y),localUniform _ _ _ _,relative _ _ _ _ _⟩

end Sparse.Inner
#print axioms Sparse.Inner.scaleMass
#print axioms Sparse.Inner.scaleFair
#print axioms Sparse.Inner.eventCap
#print axioms Sparse.Inner.sameScale
#print axioms Sparse.Inner.sampledPos
#print axioms Sparse.Inner.relative
#print axioms Sparse.Inner.conditional
#print axioms Sparse.Inner.localUniform
#print axioms Sparse.Inner.cheapSample
#print axioms Sparse.Inner.yesLaw
