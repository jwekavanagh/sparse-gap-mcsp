import Forest

namespace Sparse.Affine

variable {n : Nat} {α β γ : Type}

/-- Evaluate with independent assignments on precisely the listed sites.
This is a sum over assignments, with no division or rounding. -/
def vary : List (Fin n) → Vec n → (Vec n → Nat) → Nat
  | [], x, f => f x
  | i::s, x, f => vary s (fun j => if j=i then false else x j) f +
                  vary s (fun j => if j=i then true else x j) f

def Local (s : List (Fin n)) (f : Vec n → α) :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

def Model (s : List (Fin n)) (f : Vec n → α) (p : Law α) :=
  Local s f ∧ (s.Nodup → ∀ x g, vary s x (fun y => g (f y)) = p.M g)

theorem varyAppend (s t : List (Fin n)) (x : Vec n) (f : Vec n → Nat) :
    vary (s++t) x f = vary s x (fun y => vary t y f) := by
  induction s generalizing x with
  | nil => rfl
  | cons i s ih => simp only [List.cons_append,vary,ih]

theorem varyCongr (s : List (Fin n)) (x : Vec n) (f g : Vec n → Nat)
    (h : ∀ y, (∀ i, i ∉ s → y i = x i) → f y = g y) :
    vary s x f = vary s x g := by
  induction s generalizing x with
  | nil => exact h _ (fun _ _ => rfl)
  | cons i s ih =>
    rw [vary,vary]
    congr 1 <;> apply ih <;> intro y hy <;> apply h <;>
      intro j hj <;> simp at hj <;> rw [hy _ hj.2, ite_eq_right hj.1]

theorem localPair {s t : List (Fin n)} {f : Vec n → α} {g : Vec n → β}
    (a : Local s f) (b : Local t g) (op : α → β → γ) :
    Local (s++t) (fun y => op (f y) (g y)) := by
  intro x y h
  dsimp only; rw [a x y (fun i hi => h i (List.mem_append.mpr (.inl hi))),
    b x y (fun i hi => h i (List.mem_append.mpr (.inr hi)))]

theorem pairModel {s t : List (Fin n)} {f : Vec n → α} {g : Vec n → β}
    {p : Law α} {q : Law β} (a : Model s f p) (b : Model t g q) (op : α → β → γ) :
    Model (s++t) (fun y => op (f y) (g y)) (cross p q op) := by
  refine ⟨localPair a.1 b.1 op,?_⟩
  intro nd x h
  obtain ⟨l,r,d⟩ := List.nodup_append.mp nd
  rw [varyAppend]
  have inner (y : Vec n) : vary t y (fun z => h (op (f z) (g z))) =
      q.M (fun u => h (op (f y) u)) := by
    rw [← b.2 r y]
    apply varyCongr
    intro z hz
    rw [a.1 z y (fun i hi => hz i (fun ht => d i hi i ht rfl))]
  simp only [inner]
  exact a.2 l x (fun u => q.M (fun v => h (op u v)))

theorem mapModel {s : List (Fin n)} {f : Vec n → α}
    {p : Law α} (a : Model s f p) (op : α → β) :
    Model s (fun y => op (f y)) (image p op) :=
  ⟨fun x y h => congrArg op (a.1 x y h),fun nd x g => a.2 nd x (fun u => g (op u))⟩

def labels : Form n → List (Fin n)
  | .var i => [i]
  | .inv a => labels a
  | .sum a b | .prod a b => labels a ++ labels b

def sites : Piece n → List (Fin n)
  | .start _ _ b => labels b
  | .inv a => sites a
  | .sum a b | .prod a b => sites a ++ labels b

theorem formModel (a : Form n) : Model (labels a) (fun x => run x a) (law a) := by
  induction a with
  | var i =>
    refine ⟨fun x y h => congrArg input (h i (by simp [labels])),?_⟩
    intro nd x g
    simp [labels,vary,run,law,image,coin]
  | inv t h => exact mapModel h neg
  | sum a b h k => exact pairModel h k plus
  | prod a b h k => exact pairModel h k times

theorem priceModel (a : Piece n) (up : Bool) :
    Model (sites a) (fun x => price up x a) (dist up a) := by
  induction a with
  | start g s b => exact mapModel (formModel b) beginAt
  | inv a h => exact h
  | sum a b h => exact pairModel h (formModel b) addAt
  | prod a b h => exact pairModel h (formModel b) (mulAt up)

theorem valueLocal (a : Piece n) (h : Bool) : Local (sites a) (fun x => value a x h) := by
  induction a with
  | start g s b =>
    intro x y e
    simp only [value,val,(formModel b).1 x y e]
  | inv a ih =>
    intro x y e
    exact congrArg Bool.not (ih x y e)
  | sum a b ih => exact localPair ih (formModel b).1 (fun v t => v ^^ t.v)
  | prod a b ih => exact localPair ih (formModel b).1 (fun v t => v && t.v)

theorem varyOne (s : List (Fin n)) (x : Vec n) :
    vary s x (fun _ => 1) = 2^s.length := by
  induction s generalizing x with
  | nil => rfl
  | cons i s ih => simp only [vary,ih,List.length_cons,Nat.pow_succ]; omega

theorem massModel {s : List (Fin n)} {f : Vec n → α}
    {p : Law α} (a : Model s f p) (nd : s.Nodup) :
    mass p = 2^s.length :=
  (a.2 nd (fun _ => false) (fun _ => 1)).symm.trans (varyOne _ _)

end Sparse.Affine
#print axioms Sparse.Affine.varyAppend
#print axioms Sparse.Affine.varyCongr
#print axioms Sparse.Affine.localPair
#print axioms Sparse.Affine.pairModel
#print axioms Sparse.Affine.mapModel
#print axioms Sparse.Affine.formModel
#print axioms Sparse.Affine.priceModel
#print axioms Sparse.Affine.valueLocal
#print axioms Sparse.Affine.varyOne
#print axioms Sparse.Affine.massModel

