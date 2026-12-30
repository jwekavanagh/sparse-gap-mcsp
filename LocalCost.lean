import Sensitivity

namespace Sparse.Affine
variable {n : Nat}

theorem numLabels (b : Form n) : (labels b).length = leaves b := by
  induction b <;> simp_all [labels,leaves]

theorem numSites (a : Piece n) : (sites a).length = width a := by
  induction a <;> simp_all [sites,width,numLabels]

theorem varyAdd (s : List (Fin n)) (x : Vec n) (f g : Vec n → Nat) :
    vary s x (fun z => f z + g z) = vary s x f + vary s x g := by
  induction s generalizing x with
  | nil => rfl
  | cons i s ih => simp only [vary,ih]; omega

theorem varyConst (s : List (Fin n)) (x : Vec n) (k : Nat) :
    vary s x (fun _ => k) = 2^s.length * k := by
  induction s generalizing x with
  | nil => simp [vary]
  | cons i s ih =>
    simp only [vary,ih,List.length_cons,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm _ 2]
    omega

theorem varyMono (s : List (Fin n)) (x : Vec n) (f g : Vec n → Nat)
    (h : ∀ y, f y ≤ g y) : vary s x f ≤ vary s x g := by
  induction s generalizing x with
  | nil => exact h x
  | cons i s ih => exact Nat.add_le_add (ih _) (ih _)

def coords : Layer n → List (Fin n)
  | .empty _ => []
  | .ordinary b => labels b
  | .path a => sites a

def obscured (t : Layer n) (y : Vec n) := blind (evalLayer t) y (coords t)

/-- The adaptive budget compared with actual two-column blindness,
summed over all assignments to the distinct ordinary labels. -/
theorem localCost (t : Layer n) (up : Bool) (nd : (coords t).Nodup) (x : Vec n) :
    2 * vary (coords t) x (fun y => (pay up y t).net) ≤
    2 * vary (coords t) x (obscured t) + 2^(coords t).length * bit (!up) := by
  cases t with
  | empty g => simp [coords,vary,pay]
  | ordinary b =>
    change 2 * vary (labels b) x (fun y => (run y b).cost) ≤
      2 * vary (labels b) x (obscured (.ordinary b)) + 2^(labels b).length * bit (!up)
    have a := formModel b
    have e := expected b
    unfold charge at e
    rw [massModel a nd, ← numLabels] at e
    have h := varyMono (labels b) x (fun _ => (labels b).length)
      (fun y => (run y b).sens + obscured (.ordinary b) y) (by
        intro y
        change (labels b).length ≤ (run y b).sens + ((labels b).length - sensitive (val b) y (labels b))
        rw [ordinarySens _ _ nd]; omega)
    rw [varyAdd,varyConst,a.2 nd x Trace.sens] at h
    rw [a.2 nd x Trace.cost]
    omega
  | path a =>
    change 2 * vary (sites a) x (fun y => (price up y a).net) ≤
      2 * vary (sites a) x (obscured (.path a)) + 2^(sites a).length * bit (!up)
    have b := priceModel a up
    have e := adaptive a up
    unfold bill at e
    rw [massModel b nd, ← numSites,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm _ 2] at e
    have h := varyMono (sites a) x (fun _ => (sites a).length)
      (fun y => (price up y a).upperSens + obscured (.path a) y) (by
        intro y
        change (sites a).length ≤ (price up y a).upperSens +
          ((sites a).length - sensitive (value a) y (sites a))
        have := holeSens a y up nd
        omega)
    rw [varyAdd,varyConst,b.2 nd x Price.upperSens] at h
    rw [b.2 nd x Price.net]
    omega

end Sparse.Affine
#print axioms Sparse.Affine.numLabels
#print axioms Sparse.Affine.numSites
#print axioms Sparse.Affine.varyAdd
#print axioms Sparse.Affine.varyConst
#print axioms Sparse.Affine.varyMono
#print axioms Sparse.Affine.localCost

