import Support

namespace Sparse.Affine
abbrev Vec (n : Nat) := Fin n → Bool
variable {n : Nat}

def shift (x y z : Vec n) : Vec n := fun i => x i ^^ y i ^^ z i

/-- An affine observable preserves ternary addition, allowing a constant term. -/
structure Row (n : Nat) where
  val : Vec n → Bool
  law : ∀ x y z, val (shift x y z) = (val x ^^ val y ^^ val z)

def lit (i : Fin n) : Row n := ⟨fun x => x i, fun _ _ _ => rfl⟩
def con (b : Bool) : Row n := ⟨fun _ => b, by cases b <;> intros <;> rfl⟩
def add (p q : Row n) : Row n :=
  ⟨fun x => p.val x ^^ q.val x, by
    intro x y z
    rw [p.law, q.law]
    exact (by decide : ∀ a b c d e f : Bool,
      ((a ^^ b ^^ c) ^^ (d ^^ e ^^ f)) = ((a ^^ d) ^^ (b ^^ e) ^^ (c ^^ f))) _ _ _ _ _ _⟩

def Holds (x : Vec n) (rs : List (Row n)) (y : Vec n) :=
  ∀ r ∈ rs, r.val y = r.val x

theorem refl (x : Vec n) (rs : List (Row n)) : Holds x rs x := fun _ _ => rfl

/-- Removing one affine equation needs at most two translates of a cover.
No rank or independence assumption is required. -/
theorem expand (x : Vec n) (r : Row n) (rs : List (Row n))
    (l : List (Vec n)) (cover : ∀ y, Holds x (r::rs) y → y ∈ l) :
    ∃ k : List (Vec n), k.length ≤ l.length*2 ∧ ∀ y, Holds x rs y → y ∈ k := by
  classical
  have take (y) (h : Holds x rs y) (e : r.val y = r.val x) : y ∈ l := by
    apply cover
    intro s hs
    rcases List.mem_cons.mp hs with eq | mem
    · exact eq.symm ▸ e
    · exact h _ mem
  by_cases ex : ∃ z, Holds x rs z ∧ r.val z ≠ r.val x
  · obtain ⟨z,hz,ne⟩ := ex
    refine ⟨l ++ l.map (shift x z), by simp; omega, ?_⟩
    intro y hy
    by_cases eq : r.val y = r.val x
    · exact List.mem_append.mpr (.inl (take y hy eq))
    apply List.mem_append.mpr
    right
    refine List.mem_map.mpr ⟨shift x z y, take _ ?_ ?_, ?_⟩
    · intro s hs
      rw [s.law,hz s hs,hy s hs]
      cases s.val x <;> rfl
    · rw [r.law]
      exact (by decide : ∀ a b c : Bool, b ≠ a → c ≠ a → (a ^^ b ^^ c) = a) _ _ _ ne eq
    · funext i
      simp only [shift]
      exact (by decide : ∀ a b c : Bool, (a ^^ b ^^ (a ^^ b ^^ c)) = c) _ _ _
  · exact ⟨l,by omega,fun y h => take y h (Classical.byContradiction fun ne => ex ⟨y,h,ne⟩)⟩

theorem dimension (x : Vec n) (rs : List (Row n)) (l : List (Vec n)) (M : Nat)
    (cover : ∀ y, Holds x rs y → y ∈ l) (small : l.length ≤ 2^M) :
    n ≤ M+rs.length := by
  induction rs generalizing l M with
  | nil =>
    have a := Sparse.volume n [] x l (by simp) (fun y _ => cover y (by simp [Holds]))
    by_cases b : M < n
    · have bad : 2^(M+1) ≤ 2^n := Nat.pow_le_pow_right (by decide) b
      have p : 0 < 2^M := Nat.pow_pos (by decide)
      rw [Nat.pow_succ] at bad
      omega
    · omega
  | cons r rs ih =>
    obtain ⟨k,h,c⟩ := expand x r rs l cover
    have a := ih k (M+1) c (by rw [Nat.pow_succ]; omega)
    simp; omega

abbrev Fn (n : Nat) := Vec n → Bool → Bool
def plain (f : Vec n → Bool) : Fn n := fun x _ => f x
def bit (b : Bool) : Nat := if b then 1 else 0

/-- The same residual works for every value of a free hole. A fixed
hole can be represented by making the expression ignore its last input. -/
def Cert (x : Vec n) (f : Fn n) (e : Nat) (live : Bool) : Prop :=
  ∃ (rs : List (Row n)) (r : Row n), rs.length ≤ e ∧
    (∀ y, Holds x rs y → ∀ u, f y u = r.val y) ∧
    (live = false → ∀ y, r.val y = r.val x)

def Fixes (x : Vec n) (f : Fn n) (k : Nat) : Prop :=
  ∃ rs : List (Row n), rs.length ≤ k ∧ ∀ y, Holds x rs y → ∀ u, f y u = f x false

variable {x : Vec n} {f g : Fn n} {e a : Nat} {l b : Bool}

theorem close (c : Cert x f e l) : Fixes x f (e + bit l) := by
  obtain ⟨rs,r,h,p,d⟩ := c
  cases l with
  | false =>
    refine ⟨rs,by simp [bit,h],?_⟩
    intro y hy u
    rw [p y hy u, p x (refl x rs) false, d rfl y]
  | true =>
    refine ⟨r::rs,by simp [bit,h],?_⟩
    intro y hy u
    rw [p y (fun s hs => hy s (List.mem_cons_of_mem _ hs)) u, p x (refl x rs) false]
    exact hy r (by simp)

theorem widen (c : Cert x f e l) (h : e ≤ a) : Cert x f a l := by
  obtain ⟨rs,r,k,p,d⟩ := c
  exact ⟨rs,r,Nat.le_trans k h,p,d⟩

theorem parity (c : Cert x f e l) (d : Cert x g a b) :
    Cert x (fun y u => f y u ^^ g y u) (e+a) (l || b) := by
  obtain ⟨rs,r,h,p,t⟩ := c
  obtain ⟨ss,s,k,q,v⟩ := d
  refine ⟨rs++ss,add r s,by simp;omega,?_,?_⟩
  · intro y hy u
    dsimp only; rw [p y (fun i hi => hy i (List.mem_append.mpr (.inl hi))) u,
        q y (fun i hi => hy i (List.mem_append.mpr (.inr hi))) u]
    rfl
  · intro z y
    simp at z
    simp only [add,t z.1 y,v z.2 y]

theorem blocked (c : Cert x f e l) (z : f x false = false) (g : Fn n) :
    Cert x (fun y u => f y u && g y u) (e+bit l) false := by
  obtain ⟨rs,h,p⟩ := close c
  exact ⟨rs,con false,h,fun y hy u => by dsimp only; rw [p y hy u,z];rfl,fun _ _ => rfl⟩

theorem transmit (c : Cert x f e l) (d : Cert x g a b) (z : g x false = true) :
    Cert x (fun y u => f y u && g y u) (e+a+bit b) l := by
  obtain ⟨rs,r,h,p,t⟩ := c
  obtain ⟨ss,k,q⟩ := close d
  refine ⟨rs++ss,r,by simp;omega,?_,t⟩
  intro y hy u
  dsimp only; rw [p y (fun i hi => hy i (List.mem_append.mpr (.inl hi))) u,
      q y (fun i hi => hy i (List.mem_append.mpr (.inr hi))) u,z,Bool.and_true]

end Sparse.Affine
#print axioms Sparse.Affine.add
#print axioms Sparse.Affine.expand
#print axioms Sparse.Affine.dimension
#print axioms Sparse.Affine.close
#print axioms Sparse.Affine.widen
#print axioms Sparse.Affine.parity
#print axioms Sparse.Affine.blocked
#print axioms Sparse.Affine.transmit

#print axioms Sparse.Affine.refl
