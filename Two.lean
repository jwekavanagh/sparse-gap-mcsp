import Fees
import Sampler

namespace Sparse.Lower
open Sparse.Pack Sparse.Cut Sparse.Elim Sparse.Groups Sparse.Extract
open Sparse.Affine Sparse.Inner
variable {m w M g K J e n b L s h : Nat} {α : Type}

theorem cancel (X C J u loss E : Nat) (pos : 0 < u)
    (pack : X*((J+1)*u) ≤ C*((J+1)*u)+X*u+(J+1)*(4*loss))
    (a : loss ≤ u*E) :
    X*(J+1) ≤ C*(J+1)+X+(4*E)*(J+1) := by
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc X,Nat.mul_assoc C]
  refine Nat.le_trans pack (Nat.add_le_add (Nat.le_refl _) ?_)
  have k := Nat.mul_le_mul_left (J+1) (Nat.mul_le_mul_left 4 a)
  exact Nat.le_trans k (Nat.le_of_eq (by ac_rfl))

theorem combine (m g S X Q C R T M E J : Nat)
    (slot : 2*m+S+Q ≤ g+X+2*M+1) (raw : X ≤ m)
    (pay : C+R ≤ S+T+(M+E))
    (pred : X*(J+1) ≤ C*(J+1)+X+(4*E)*(J+1)) :
    (2*m+Q+R)*(J+1) ≤ (g+T+3*M+1+5*E)*(J+1)+m := by
  have a := Nat.mul_le_mul_right (J+1) slot
  have b := Nat.mul_le_mul_right (J+1) pay
  simp only [Nat.add_mul,Nat.mul_assoc] at a b pred ⊢
  omega

theorem estimate (t : Tree m w) (pack : Packed K t) (d : Fin m)
    (p : Law (Vec m)) (q : Law α) (input : α → Vec m) (fair : Name.Fair p)
    (same : mass p = mass q) (pos : 0 < mass q)
    (law : Name.Close p q input (J*(2*K+1)) e) (err : 4*e ≤ mass q)
    (yes : ∀ a, Accept (eval t) (input a))
    (l : List (Vec m)) (cover : ∀ y, Accept (eval t) y → y ∈ l) (small : l.length ≤ 2^M)
    (slot : 2*m+supply t+excess t ≤ g+(once t).length+2*M+1)
    (x : Vec m) (okX : Accept (eval t) x) :
    (2*m+excess t+reused t)*(J+1) ≤
      (g+cuts t+3*M+1+5*(M*(2*K+1)))*(J+1)+m := by
  classical
  let z := fun a => Classical.choose (yes a)
  let r := fun a => trace t (feed (input a) (z a))
  let u := fun a => Sum.elim (z a) (r a)
  have good (a) : Solves t (feed (input a) (z a)) (r a) :=
    (graph _ _ _).mpr ⟨Classical.choose_spec (yes a),rfl⟩
  have lossBound := meanErrors t d q input u (M*(2*K+1))
    (fun a => (equations _ _).mpr (good a))
    (fun a => (firstLoss t pack _ _ _ (good a) l cover small).1)
  have pp := packing fair same law err u (parameters t) (Extract.complete t)
    (rules t d) (cleanRules t d) (ruleSize t K pack d)
  have count := cancel _ _ _ _ _ _ pos pp lossBound
  have eq : (rules t d).length = (once t).length := by rw [rules,List.length_map,sizeGuess]
  rw [eq] at count
  obtain ⟨v,a,ha⟩ := (acceptance t x).mp okX
  have a1 := looseBound t x v a ha l cover small
  have a2 := (firstLoss t pack x v a ha l cover small).1
  have pay := Nat.le_trans (Extract.aggregate t pack d)
    (Nat.add_le_add (Nat.le_refl _) (Nat.le_trans a1 (Nat.add_le_add (Nat.le_refl _) a2)))
  have bnd : (once t).length ≤ m :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)
  exact combine _ _ _ _ _ _ _ _ _ _ _ slot bnd pay count

theorem gapTwo {a : Index m n} {f : (Source m w → Bool) → Bool}
    (c : Circuit _ g f) (v : Gap a L s f) (room : n+s+2 ≤ 2^h)
    (budget : reserve b ≤ L) (positive : 0 < n) (pk : 0 < K)
    (distance : 4 * (Inner.pairs (J*(2*K+1)) * (n + omitCountFor n L b * 2^b)) ≤ n*2^b) :
    ∃ t : Tree m w, eval t = f ∧ Packed K t ∧ size t ≤ g ∧ cuts t*K ≤ g ∧
      (2*m+excess t+reused t)*(J+1) ≤
       (g+cuts t+3*bits s h+1+5*(bits s h*(2*K+1)))*(J+1)+m := by
  obtain ⟨t,eq,p,j,k,_,slot,_⟩ := gapForest c v room K pk
  subst f
  obtain ⟨fair,same,pos,yes,law,rel⟩ := yesLaw v budget positive (J*(2*K+1))
  have err : 4*deviation m n b (omitCountFor n L b) (J*(2*K+1)) ≤ mass (sampled m n b) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos positive (Nat.pow_pos (by decide : 0 < 2) (n:=b)))
    rw [Nat.mul_assoc,rel,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ distance
  refine ⟨t,rfl,p,j,k,?_⟩
  exact estimate t p (a.slot (fun _ => false)) _ _ _ fair same pos law err yes _
    (Inner.cover v) (smallWords a room) slot _ (nonemptyGap v)

end Sparse.Lower
#print axioms Sparse.Lower.cancel
#print axioms Sparse.Lower.combine
#print axioms Sparse.Lower.estimate
#print axioms Sparse.Lower.gapTwo
