import Allowance

namespace Sparse.Affine
variable {n : Nat}

/-- An empty chain can be any unary function after constant propagation.
A removed hole can also leave an ordinary formula on its own. -/
inductive Layer (n : Nat) where
  | empty (g : Bool → Bool)
  | ordinary (b : Form n)
  | path (a : Piece n)

def evalLayer : Layer n → Fn n
  | .empty g => fun _ h => g h
  | .ordinary b => val b
  | .path a => value a

def pay (up : Bool) (x : Vec n) : Layer n → Price
  | .empty _ => ⟨0,0,false⟩
  | .ordinary b => beginAt (run x b)
  | .path a => price up x a

theorem keep (a : Layer n) (up : Bool) (x : Vec n) (h : Bool) :
    let p := pay up x a
    ∃ rs : List (Row n), rs.length ≤ p.net+1+bit p.detached ∧
      ∀ y, Holds x rs y → ∀ u, (p.detached = true ∨ u = h) →
        evalLayer a y u = evalLayer a x h := by
  cases a with
  | path a => exact keepPiece a up x h
  | empty g =>
    refine ⟨[],by simp,?_⟩
    intro y hy u hu
    simp [pay] at hu
    rw [hu]; rfl
  | ordinary b =>
    obtain ⟨rs,hb,k⟩ := close (sound b x)
    refine ⟨rs,?_,fun y hy u _ => k y hy u⟩
    have : bit (run x b).live ≤ 1 := by cases (run x b).live <;> decide
    simp only [pay,beginAt]
    omega

theorem attached (a : Layer n) (x : Vec n) : (pay false x a).detached = false := by
  cases a with
  | path a => exact bottom a x
  | _ => rfl

/-- Every upper hole is the value of an arbitrary binary junction. -/
inductive Cluster (n : Nat) where
  | base (a : Layer n) (h : Bool)
  | join (a : Layer n) (g : Bool → Bool → Bool) (l r : Cluster n)

def output (x : Vec n) : Cluster n → Bool
  | .base a h => evalLayer a x h
  | .join a g l r => evalLayer a x (g (output x l) (output x r))

def slots : Cluster n → Nat
  | .base _ _ => 1
  | .join _ _ l r => slots l + slots r

def positions : Cluster n → Nat
  | .base _ _ => 1
  | .join _ _ l r => 1 + positions l + positions r

def net (x : Vec n) : Cluster n → Nat
  | .base a _ => (pay false x a).net
  | .join a _ l r => (pay true x a).net + net x l + net x r

theorem count (t : Cluster n) : positions t + 1 = 2*slots t ∧ 1 ≤ positions t := by
  induction t with
  | base a h => exact ⟨rfl,Nat.le_refl _⟩
  | join a g l r hl hr =>
    simp only [positions,slots]
    constructor <;> omega

theorem cluster (t : Cluster n) (x : Vec n) :
    ∃ rs : List (Row n), rs.length ≤ positions t + net x t ∧
      ∀ y, Holds x rs y → output y t = output x t := by
  induction t with
  | base a h =>
    obtain ⟨rs,b,p⟩ := keep a false x h
    rw [attached] at b
    refine ⟨rs,?_,fun y hy => p y hy h (.inr rfl)⟩
    simp only [positions,net]; simp [bit] at b; omega
  | join a g l r hl hr =>
    let h := g (output x l) (output x r)
    obtain ⟨rs,b,p⟩ := keep a true x h
    cases e : (pay true x a).detached with
    | true =>
      -- Drop BOTH subtrees. The unused rows of just one child already suffice.
      have := (count l).2
      rw [e] at b
      refine ⟨rs,?_,fun y hy => p y hy _ (.inl e)⟩
      simp only [positions,net]; simp [bit] at b; omega
    | false =>
      obtain ⟨ls,bl,pl⟩ := hl
      obtain ⟨ks,br,pr⟩ := hr
      rw [e] at b
      refine ⟨rs++(ls++ks),?_,?_⟩
      · simp only [positions,net,List.length_append]; simp [bit] at b; omega
      intro y hy
      have w : Holds x rs y := fun i hi => hy _ (List.mem_append.mpr (.inl hi))
      have u : Holds x ls y := fun i hi =>
        hy _ (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hi))))
      have v : Holds x ks y := fun i hi =>
        hy _ (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr hi))))
      simp only [output,pl y u,pr y v]
      exact p y w h (.inr rfl)

def hidden (ts : List (Cluster n)) := (ts.map slots).sum
def lengthBudget (ts : List (Cluster n)) := (ts.map positions).sum
def extra (x : Vec n) (ts : List (Cluster n)) := (ts.map (net x)).sum

theorem chainCount (ts : List (Cluster n)) :
    lengthBudget ts + ts.length = 2 * hidden ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have := count t
    simp only [lengthBudget,hidden,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem allRows (ts : List (Cluster n)) (x : Vec n) :
    ∃ rs : List (Row n), rs.length ≤ lengthBudget ts + extra x ts ∧
      ∀ y, Holds x rs y → ∀ t ∈ ts, output y t = output x t := by
  induction ts with
  | nil => exact ⟨[],Nat.le_refl _,by simp⟩
  | cons t ts ih =>
    obtain ⟨rs,h,p⟩ := cluster t x
    obtain ⟨ss,b,q⟩ := ih
    refine ⟨rs++ss,?_,?_⟩
    · simp only [lengthBudget,extra,List.map_cons,List.sum_cons,List.length_append] at b ⊢
      omega
    intro y hy a ha
    rcases List.mem_cons.mp ha with e | k
    · subst a; exact p y (fun i hi => hy _ (List.mem_append.mpr (.inl hi)))
    · exact q y (fun i hi => hy _ (List.mem_append.mpr (.inr hi))) a k

/-- A sample may use additional pins, including internal variables and
exceptional sites. The supplied list covers solutions only on ordinary
coordinates. Multiple witnesses do not contribute to its length. -/
theorem forestDimension (ts : List (Cluster n)) (x : Vec n) (pins : List (Row n))
    (catalog : List (Vec n)) (M : Nat)
    (small : catalog.length ≤ 2^M)
    (lift : ∀ y, Holds x pins y → (∀ t ∈ ts, output y t = output x t) → y ∈ catalog) :
    n ≤ M+pins.length+lengthBudget ts+extra x ts := by
  obtain ⟨rs,h,p⟩ := allRows ts x
  have d := dimension x (pins++rs) catalog M (fun y hy =>
    lift y (fun i hi => hy _ (List.mem_append.mpr (.inl hi)))
      (p y (fun i hi => hy _ (List.mem_append.mpr (.inr hi))))) small
  rw [List.length_append] at d
  omega

end Sparse.Affine
#print axioms Sparse.Affine.keep
#print axioms Sparse.Affine.attached
#print axioms Sparse.Affine.count
#print axioms Sparse.Affine.cluster
#print axioms Sparse.Affine.chainCount
#print axioms Sparse.Affine.allRows
#print axioms Sparse.Affine.forestDimension


