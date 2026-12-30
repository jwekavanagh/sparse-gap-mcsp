import Sites

namespace Sparse.Affine
variable {n : Nat}

def toggle (x : Vec n) (i : Fin n) : Vec n := fun j => if j=i then !x j else x j
def delta (f : Fn n) (x : Vec n) (i : Fin n) :=
  bit ((f x false ^^ f (toggle x i) false) || (f x true ^^ f (toggle x i) true))
def sensitive (f : Fn n) (x : Vec n) (s : List (Fin n)) := (s.map (delta f x)).sum
def blind (f : Fn n) (x : Vec n) (s : List (Fin n)) := s.length - sensitive f x s

theorem timesSum {α : Type} (s : List α) (f : α → Nat) (k : Nat) :
    (s.map (fun i => f i * k)).sum = (s.map f).sum * k := by
  induction s <;> simp_all [Nat.add_mul]

theorem insensitive {α : Type} {s : List (Fin n)} {f : Vec n → α}
    (h : Local s f) (x : Vec n) (i : Fin n) (hi : i ∉ s) : f (toggle x i) = f x := by
  apply h
  intro j hj
  have z : j ≠ i := by intro e; subst j; contradiction
  simp [toggle,z]

def merge (m : Bool) (f : Fn n) (b : Form n) : Fn n :=
  fun y h => if m then f y h && (run y b).v else f y h ^^ (run y b).v

theorem disjointSum {s : List (Fin n)} {f : Fn n}
    (a : ∀ h, Local s (fun x => f x h)) (b : Form n)
    (nd : (s++labels b).Nodup) (x : Vec n) (m : Bool) :
    sensitive (merge m f b) x (s++labels b) =
    sensitive f x s * bit (!m || (run x b).v) +
    sensitive (val b) x (labels b) * bit (!m || f x false || f x true) := by
  have d := (List.nodup_append.mp nd).2.2
  have left : (s.map (delta (merge m f b) x)) =
      s.map (fun i => delta f x i * bit (!m || (run x b).v)) := by
    apply List.map_congr_left
    intro i hi
    have e := insensitive (formModel b).1 x i (fun hb => d i hi i hb rfl)
    simp only [delta,merge,e]
    exact (by decide : ∀ m v r s t u : Bool,
      bit (((if m then r && v else r ^^ v) ^^ (if m then s && v else s ^^ v)) ||
        ((if m then t && v else t ^^ v) ^^ (if m then u && v else u ^^ v))) =
        bit ((r ^^ s) || (t ^^ u)) * bit (!m || v)) m _ _ _ _ _
  have right : ((labels b).map (delta (merge m f b) x)) =
      (labels b).map (fun i => delta (val b) x i * bit (!m || f x false || f x true)) := by
    apply List.map_congr_left
    intro i hi
    have e (h) : f (toggle x i) h = f x h :=
      insensitive (a h) x i (fun hs => d i hs i hi rfl)
    simp only [delta,merge,val,e]
    exact (by decide : ∀ m v w r s : Bool,
      bit (((if m then r && v else r ^^ v) ^^ (if m then r && w else r ^^ w)) ||
        ((if m then s && v else s ^^ v) ^^ (if m then s && w else s ^^ w))) =
        bit ((v ^^ w) || (v ^^ w)) * bit (!m || r || s)) m _ _ _ _
  simp only [sensitive,List.map_append,List.sum_append,left,right,timesSum]

theorem flipInv (f : Fn n) (x : Vec n) (s : List (Fin n)) :
    sensitive (fun y h => !(f y h)) x s = sensitive f x s := by
  unfold sensitive
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp [delta]

theorem valLocal (a : Form n) (h : Bool) : Local (labels a) (fun x => val a x h) :=
  fun x y e => congrArg Trace.v ((formModel a).1 x y e)

theorem ordinarySens (a : Form n) (x : Vec n) (nd : (labels a).Nodup) :
    sensitive (val a) x (labels a) = (run x a).sens := by
  induction a with
  | var i => simp [sensitive,delta,val,run,input,toggle,labels,bit]
  | inv a ih => exact (flipInv (val a) x (labels a)).trans (ih nd)
  | sum a b ih jh =>
    obtain ⟨l,r,_⟩ := List.nodup_append.mp nd
    have e := disjointSum (valLocal a) b nd x false
    rw [ih l,jh r] at e
    simp [bit] at e; exact e
  | prod a b ih jh =>
    obtain ⟨l,r,_⟩ := List.nodup_append.mp nd
    have e := disjointSum (valLocal a) b nd x true
    rw [ih l,jh r] at e
    simp [val] at e; exact e

theorem holeSens (a : Piece n) (x : Vec n) (up : Bool) (nd : (sites a).Nodup) :
    sensitive (value a) x (sites a) ≤ (price up x a).upperSens := by
  induction a with
  | start m s b =>
    change sensitive _ _ (labels b) ≤ (run x b).sens
    rw [← ordinarySens b x nd]
    apply Nat.le_of_eq
    unfold sensitive
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    simp only [delta,value,val]
    cases m <;> cases s <;> cases (run x b).v <;> cases (run (toggle x i) b).v <;> rfl
  | inv a ih => exact Nat.le_trans (Nat.le_of_eq (flipInv (value a) x (sites a))) (ih nd)
  | sum a b ih =>
    obtain ⟨l,r,_⟩ := List.nodup_append.mp nd
    have e := disjointSum (valueLocal a) b nd x false
    rw [ordinarySens b x r] at e
    change sensitive (merge false (value a) b) x (sites a++labels b) ≤
      (price up x a).upperSens + (run x b).sens
    rw [e]
    simpa [bit] using ih l
  | prod a b ih =>
    obtain ⟨l,r,_⟩ := List.nodup_append.mp nd
    have e := disjointSum (valueLocal a) b nd x true
    rw [ordinarySens b x r] at e
    change sensitive (merge true (value a) b) x (sites a++labels b) ≤
      (price up x a).upperSens * bit (run x b).v + (run x b).sens
    rw [e]
    simp only [Bool.not_true,Bool.false_or]
    apply Nat.add_le_add (Nat.mul_le_mul_right _ (ih l))
    cases (value a x false || value a x true) <;> simp [bit]

end Sparse.Affine
#print axioms Sparse.Affine.timesSum
#print axioms Sparse.Affine.insensitive
#print axioms Sparse.Affine.disjointSum
#print axioms Sparse.Affine.flipInv
#print axioms Sparse.Affine.valLocal
#print axioms Sparse.Affine.ordinarySens
#print axioms Sparse.Affine.holeSens

