import Copies

namespace Sparse.Savings
open Sparse.Cut Sparse.Pack Sparse.Elim Sparse.Groups Sparse.Extract Sparse.Witness Sparse.Copies
variable {m w : Nat}

def rebate (r : Nat) := (r-1) - halfPrice r
def bonus (r : Nat) := if r = 0 then 0 else max 1 (r/2)
def heavy (t : Tree m w) := ((roots t).map fun i => rebate (degree t i)).sum
def credit (t : Tree m w) := ((List.finRange w).map fun i => bonus (wk t i)).sum

theorem third (t : Tree m w) : load t onlyWitness ≤ 3 * credit t := by
  rw [← readsAll]
  unfold credit
  generalize List.finRange w = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    apply Nat.add_le_add _ ih
    unfold bonus;split <;> omega

theorem rootFee {K} (t : Tree m w) (p : Packed K t) (d : Fin m) (i : Wire t) :
    halfPrice (Groups.count use (.inr i) ((rules t d).map (scrub (mask t)))) + rebate (degree t i) ≤ degree t i - 1 +
      (if degree t i = 1 then 1 else 0) + (if loose t i then 1 else 0) := by
  rw [countScrub]; simp only [mask,Bool.false_eq_true,↓reduceIte]
  have a := usesBound t d (.inr i)
  rw [par,rootCount] at a
  have b := positive t p i
  unfold rebate halfPrice loose
  simp only [decide_eq_true_eq]
  split <;> split <;> omega

theorem allFees {K} (t : Tree m w) (p : Packed K t) (d : Fin m) :
    charge use halfPrice ((roots t).map Sum.inr) ((rules t d).map (scrub (mask t))) + heavy t ≤
      surplus t + cuts t + ((roots t).filter (loose t)).length := by
  obtain ⟨a,b⟩ := costSum t
  rw [← a,← b]
  unfold heavy
  generalize roots t = l
  unfold charge
  induction l with
  | nil => simp
  | cons i l ih =>
    have h := rootFee t p d i
    cases k : loose t i <;>
      simp only [k,List.filter_cons,↓reduceIte,Bool.false_eq_true,List.length_cons,
        List.map_cons,List.sum_cons] at h ⊢ <;> omega

theorem witnessFees (t : Tree m w) (d : Fin m) :
    charge use halfPrice ((List.finRange w).map Sum.inl) ((rules t d).map (scrub (mask t))) + credit t ≤ load t onlyWitness := by
  rw [← readsAll]
  unfold charge credit
  generalize List.finRange w = l
  induction l with
  | nil => simp
  | cons i l ih =>
    have h := usesBound t d (.inl i)
    rw [witnessCount] at h

    simp only [List.map_cons,List.sum_cons]
    rw [countScrub]
    simp only [mask,decide_eq_true_eq]
    unfold bonus halfPrice at ih ⊢
    split <;> split <;> omega

theorem aggregate {K} (t : Tree m w) (p : Packed K t) (d : Fin m) :
    charge use halfPrice (parameters t) ((rules t d).map (scrub (mask t))) + (heavy t + credit t) ≤
      supply t + cuts t + ((roots t).filter (loose t)).length := by
  have a := allFees t p d
  have b := witnessFees t d
  have k := Nat.add_le_add a b
  rw [supply,parameters,show ∀ s u : List (Param t), charge use halfPrice (s++u) ((rules t d).map (scrub (mask t))) =
    charge use halfPrice s ((rules t d).map (scrub (mask t))) + charge use halfPrice u ((rules t d).map (scrub (mask t))) from by
      intro s u; simp [charge,List.sum_append]]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans k (Nat.le_of_eq (by ac_rfl)))

end Sparse.Savings
#print axioms Sparse.Savings.third
#print axioms Sparse.Savings.rootFee
#print axioms Sparse.Savings.allFees
#print axioms Sparse.Savings.witnessFees
#print axioms Sparse.Savings.aggregate
