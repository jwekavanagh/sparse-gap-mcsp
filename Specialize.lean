import Resampling

namespace Sparse.Specialize
open Sparse.Affine Sparse.Name Sparse.Neighborhood
variable {n j K : Nat}

theorem formBound (a : Form n) (x : Vec n) :
    (Affine.run x a).cost + 1 ≤ (labels a).length := by
  induction a with
  | var => simp [Affine.run,labels,input]
  | inv a ih => exact ih
  | sum a b l r => simp only [labels,List.length_append,Affine.run,Affine.plus];omega
  | prod a b l r =>
    simp only [labels,List.length_append,Affine.run,times,bit]
    split <;> split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

theorem pathBound (a : Piece n) (up : Bool) (x : Vec n) :
    (price up x a).net ≤ (sites a).length := by
  induction a with
  | start g s b => exact Nat.le_trans (Nat.le_succ _) (formBound b x)
  | inv a ih => exact ih
  | sum a b ih =>
    have h := formBound b x
    simp only [sites,List.length_append,price,addAt];omega
  | prod a b ih =>
    have h := formBound b x
    simp only [sites,List.length_append,price,mulAt,bit]
    split <;> split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

theorem priceBound (t : Layer n) (up : Bool) (x : Vec n) :
    (pay up x t).net ≤ (coords t).length := by
  cases t with
  | empty => exact Nat.le_refl _
  | ordinary a => exact Nat.le_trans (Nat.le_succ _) (formBound a x)
  | path a => exact pathBound a up x

theorem payLocal (t : Layer n) (up : Bool) : Local (coords t) (fun x => (pay up x t).net) := by
  intro x y h
  cases t with
  | empty => rfl
  | ordinary a => exact congrArg Trace.cost ((formModel a).1 x y h)
  | path a => exact congrArg Price.net ((priceModel a up).1 x y h)

theorem evaluated (t : Layer n) : Local (coords t) (evalLayer t) := by
  intro x y h
  funext v
  cases t with
  | empty => rfl
  | ordinary a => exact valLocal a v x y h
  | path a => exact valueLocal a v x y h

theorem blindDepends (t : Layer n) : Local (coords t) (obscured t) := by
  intro x y h
  have e : delta (evalLayer t) x = delta (evalLayer t) y := by
    funext i
    have d := evaluated t (toggle x i) (toggle y i) (fun k hk => by simp [toggle,h k hk])
    rw [delta,delta,d,evaluated t x y h]
  simp only [obscured,blind,sensitive,e]

def sameFixed (b : Board n j K) (p : Profile b) (c : Fin j) (x y : Vec n) :=
  ∀ i ∈ b.sites c, i ∉ exterior b p c → x i = y i

structure Design (b : Board n j K) (p : Profile b) where
  layer : Fin j → Vec n → Layer n
  stable : ∀ c x y, sameFixed b p c x y → layer c x = layer c y
  exactAt : ∀ c x, evalLayer (layer c x) x = b.out c x
  unique : ∀ c x, (coords (layer c x)).Nodup
  live : ∀ c x, coords (layer c x) ⊆ exterior b p c

variable {b : Board n j K} {p : Profile b}

theorem lengths (d : Design b p) (c : Fin j) (x : Vec n) :
    (coords (d.layer c x)).length ≤ (exterior b p c).length :=
  (d.unique c x).length_le_of_subset (d.live c x)

theorem properAt (d : Design b p) (c : Fin j) (x : Vec n) :
    proper K (d.layer c x) :=
  ⟨d.unique c x,Nat.le_trans (lengths d c x) (lengthBound b p c)⟩

def bill (d : Design b p) (c : Fin j) (up : Bool) : Charge n K K where
  sites := b.sites c
  resampled := exterior b p c
  cost x := (pay up x (d.layer c x)).net
  size := b.width c
  count := lengthBound b p c
  bounded x := Nat.le_trans (priceBound _ _ _) (properAt d c x).2
  locality := by
    intro x y h
    dsimp only
    rw [d.stable c x y (fun i hi _ => h i hi)]
    exact payLocal _ _ x y (fun i hi => h i (subSites b p c (d.live c y hi)))

theorem netAt (d : Design b p) (c : Fin j) (up : Bool) (x : Vec n) :
    (rate K x up (d.layer c x)).mean = avg (bill d c up) x := by
  change 2^(K-(coords (d.layer c x)).length)*vary _ x (fun y => (pay up y (d.layer c x)).net) =
    2^(K-(exterior b p c).length)*vary (exterior b p c) x (fun y => (pay up y (d.layer c y)).net)
  rw [← scaledOn _ _ (d.live c x) (lengthBound _ _ _) (properAt d c x).2 x _ (payLocal _ _)]
  apply congrArg (Nat.mul _)
  apply varyCongr
  intro y hy
  rw [d.stable c y x (fun i _ hi => hy i hi)]


theorem countBlind (f : Fn n) (y : Vec n) (s : List (Fin n)) :
    blind f y s = (s.filter fun i => decide (delta f y i = 0)).length := by
  suffices sensitive f y s + (s.filter fun i => decide (delta f y i = 0)).length = s.length by
    unfold blind;omega
  unfold sensitive
  induction s with
  | nil => rfl
  | cons i s ih =>
    have h : delta f y i = 0 ∨ delta f y i = 1 := by unfold delta bit;split <;> simp
    rcases h with e|e <;>
      simp only [List.filter_cons,List.map_cons,List.sum_cons,List.length_cons,e,
        decide_true,↓reduceIte,show decide (1 = 0) = false by decide,Bool.false_eq_true] <;> omega

theorem retained (d : Design b p) (c : Fin j) (x y : Vec n)
    (r : sameFixed b p c y x) :
    obscured (d.layer c x) y ≤ (fee b p c).cost y := by
  change blind _ y _ ≤ blind _ y _
  rw [countBlind,countBlind]
  apply List.Nodup.length_le_of_subset ((d.unique c x).filter _)
  intro i hi
  obtain ⟨m,e⟩ := List.mem_filter.mp hi
  have u := d.live c x m
  refine List.mem_filter.mpr ⟨u,?_⟩
  have a : evalLayer (d.layer c x) y = b.out c y := by rw [← d.stable c y x r,d.exactAt]
  have t : sameFixed b p c (toggle y i) x := by
    intro k hk h
    have ne : k ≠ i := fun z => h (z ▸ u)
    simp [toggle,ne,r k hk h]
  have g : evalLayer (d.layer c x) (toggle y i) = b.out c (toggle y i) := by
    rw [← d.stable c (toggle y i) x t,d.exactAt]
  simp only [delta,a,g] at e
  exact e

theorem blindAt (d : Design b p) (c : Fin j) (up : Bool) (x : Vec n) :
    (rate K x up (d.layer c x)).blindMean ≤ avg (fee b p c) x := by
  change 2^(K-(coords (d.layer c x)).length)*vary _ x (obscured (d.layer c x)) ≤
    2^(K-(exterior b p c).length)*vary (exterior b p c) x (fee b p c).cost
  rw [← scaledOn _ _ (d.live c x) (lengthBound _ _ _) (properAt d c x).2 x _ (blindDepends _)]
  apply Nat.mul_le_mul_left
  let f := obscured (d.layer c x)
  let g := (fee b p c).cost
  rw [varyCongr _ x f (fun y => min (f y) (g y)) (by
    intro y hy
    exact (Nat.min_eq_left (retained d c x y (fun i _ hi => hy i hi))).symm)]
  exact varyMono _ _ _ _ (fun _ => Nat.min_le_right _ _)

end Sparse.Specialize
#print axioms Sparse.Specialize.formBound
#print axioms Sparse.Specialize.pathBound
#print axioms Sparse.Specialize.priceBound
#print axioms Sparse.Specialize.payLocal
#print axioms Sparse.Specialize.evaluated
#print axioms Sparse.Specialize.blindDepends
#print axioms Sparse.Specialize.lengths
#print axioms Sparse.Specialize.properAt
#print axioms Sparse.Specialize.netAt
#print axioms Sparse.Specialize.countBlind
#print axioms Sparse.Specialize.retained
#print axioms Sparse.Specialize.blindAt
