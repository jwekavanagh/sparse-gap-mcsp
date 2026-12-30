import Budget

namespace Sparse.Affine

/-- The path from the first ordinary sibling of a hole to the root.
At the first gate a signed hole is combined with the ordinary subtree.
All ordinary subtrees may contain phases. -/
inductive Piece (n : Nat) where
  | start (isAnd sign : Bool) (b : Form n)
  | inv (a : Piece n)
  | sum (a : Piece n) (b : Form n)
  | prod (a : Piece n) (b : Form n)

variable {n : Nat}

def value : Piece n → Fn n
  | .start g s b => fun x h =>
      if g then val b x h && (h ^^ s) else val b x h ^^ (h ^^ s)
  | .inv a => fun x h => !(value a x h)
  | .sum a b => fun x h => value a x h ^^ val b x h
  | .prod a b => fun x h => value a x h && val b x h

structure Price where
  net : Nat
  upperSens : Nat
  detached : Bool

def beginAt (b : Trace) : Price := ⟨b.cost,b.sens,false⟩
def addAt (a : Price) (b : Trace) : Price :=
  ⟨a.net+b.cost,a.upperSens+b.sens,a.detached⟩

/-- Price is independent of the hole, even when its value is chosen
after seeing every ordinary bit. In upper mode a blocked product
releases the junction and earns one unit of credit. -/
def mulAt (up : Bool) (a : Price) (b : Trace) : Price :=
  ⟨a.net * bit b.v + (b.cost + bit b.live - bit (up && !b.v)),
    a.upperSens * bit b.v + b.sens, if b.v then a.detached else up⟩

def price (up : Bool) (x : Vec n) : Piece n → Price
  | .start _ _ b => beginAt (run x b)
  | .inv a => price up x a
  | .sum a b => addAt (price up x a) (run x b)
  | .prod a b => mulAt up (price up x a) (run x b)

def useHole (d h u : Bool) := if d then u else h
def Works (x : Vec n) (f : Fn n) (p : Price) :=
  ∀ h, ∃ l, Cert x (fun y u => f y (useHole p.detached h u)) (p.net+bit p.detached) l

theorem beginWorks (x : Vec n) (g s : Bool) (b : Form n) :
    Works x (value (.start g s b)) (beginAt (run x b)) := by
  intro h
  have c := sound b x
  cases g <;> cases z : (h ^^ s) <;>
    simp only [value,beginAt,useHole,bit,Bool.false_eq_true,↓reduceIte,z,
      Bool.xor_false,Bool.xor_true,Bool.and_false,Bool.and_true,Nat.add_zero]
  · exact ⟨_,c⟩
  · exact ⟨_,invert c⟩
  · exact ⟨false,[],con false,Nat.zero_le _,fun _ _ _ => rfl,fun _ _ => rfl⟩
  · exact ⟨_,c⟩

theorem addWorks {x : Vec n} {a : Piece n} (b : Form n) {p : Price}
    (ha : Works x (value a) p) :
    Works x (value (.sum a b)) (addAt p (run x b)) := by
  intro h
  obtain ⟨l,c⟩ := ha h
  refine ⟨l || (run x b).live,?_⟩
  change Cert x _ (p.net+(run x b).cost+bit p.detached) _
  rw [Nat.add_right_comm]
  exact parity c (sound b x)

theorem mulWorks {x : Vec n} {a : Piece n} (b : Form n) {p : Price}
    (up : Bool) (ha : Works x (value a) p) :
    Works x (value (.prod a b)) (mulAt up p (run x b)) := by
  intro h
  obtain ⟨l,c⟩ := ha h
  have eq : val b x false = (run x b).v := rfl
  cases z : (run x b).v with
  | true =>
    refine ⟨l,?_⟩
    have t := transmit c (sound b x) (eq.trans z)
    have k : (mulAt up p (run x b)).detached = p.detached := by simp [mulAt,z]
    rw [k]
    apply widen t
    simp [mulAt,z,bit]
    omega
  | false =>
    refine ⟨false,?_⟩
    let d := (mulAt up p (run x b)).detached
    have t := blockRight (sound b x) (eq.trans z)
      (fun y u => value a y (useHole d h u))
    apply widen t
    have w := (safe b x).2
    cases up <;> simp [mulAt,z,bit] at * <;> omega

theorem pieceSound (a : Piece n) (up : Bool) (x : Vec n) :
    Works x (value a) (price up x a) := by
  induction a with
  | start g s b => exact beginWorks x g s b
  | inv a ih =>
    intro h
    obtain ⟨l,hc⟩ := ih h
    exact ⟨l,invert hc⟩
  | sum a b ih => exact addWorks b ih
  | prod a b ih => exact mulWorks b up ih

theorem keepPiece (a : Piece n) (up : Bool) (x : Vec n) (h : Bool) :
    let p := price up x a
    ∃ rs : List (Row n), rs.length ≤ p.net+1+bit p.detached ∧
      ∀ y, Holds x rs y → ∀ u, (p.detached = true ∨ u = h) →
        value a y u = value a x h := by
  let p := price up x a
  obtain ⟨l,c⟩ := pieceSound a up x h
  obtain ⟨rs,b,r⟩ := close c
  refine ⟨rs,?_,?_⟩
  · have : bit l ≤ 1 := by cases l <;> decide
    omega
  intro y hy u hu
  have k := r y hy u
  have j := r x (refl x rs) h
  change p.detached = true ∨ u = h at hu
  change value a y (useHole p.detached h u) = value a x (useHole p.detached h false) at k
  change value a x (useHole p.detached h h) = value a x (useHole p.detached h false) at j
  rcases hu with e | e
  · simpa [useHole,e] using k.trans j.symm
  · subst u
    simpa [useHole] using k.trans j.symm

theorem bottom (a : Piece n) (x : Vec n) : (price false x a).detached = false := by
  induction a with
  | start _ _ _ => rfl
  | inv _ ih => exact ih
  | sum _ _ ih => exact ih
  | prod _ _ ih => simp [price,mulAt,ih]

end Sparse.Affine
#print axioms Sparse.Affine.beginWorks
#print axioms Sparse.Affine.addWorks
#print axioms Sparse.Affine.mulWorks
#print axioms Sparse.Affine.pieceSound
#print axioms Sparse.Affine.keepPiece
#print axioms Sparse.Affine.bottom
