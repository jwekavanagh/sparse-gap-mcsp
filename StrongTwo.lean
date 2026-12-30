import Savings
import Two
import Sampler

namespace Sparse.Strong
open Sparse.Pack Sparse.Cut Sparse.Elim Sparse.Groups Sparse.Extract
open Sparse.Lower Sparse.Savings Sparse.Copies Sparse.Witness
open Sparse.Affine Sparse.Inner
variable {m w M g K J e n b L s h : Nat} {α : Type}

theorem mean (t : Tree m w) (d : Fin m)
    (q : Law α) (x : α → Vec m) (z : α → Param t → Bool) (E : Nat)
    (success : ∀ a, ok (state t (x a) (z a)) (forest t))
    (l : List (Vec m)) (cover : ∀ y, Accept (eval t) y → y ∈ l) (small : l.length ≤ 2^M)
    (cost : ∀ a, (pins (first t) (state t (x a) (z a)) (forest t)).length ≤ E) :
    (((rules t d).map (scrub (mask t))).map (loss q x z)).sum ≤ mass q * (M+E) := by
  unfold loss
  rw [← sumLaw q _ (fun r a => miss r (x a) (z a)),← constM]
  apply q.mono
  intro a
  rw [mistakes]
  exact Nat.le_trans (vary t _ _ (success a) l cover small) (Nat.add_le_add (Nat.le_refl _) (cost a))

theorem addCredit (m g S X Q C R T M E J : Nat)
    (slot : 2*m+S+Q ≤ g+X+2*M+1) (raw : X ≤ m)
    (pay : C+R ≤ S+T+(M+E))
    (pred : X*(J+1) ≤ C*(J+1)+X+(4*(M+E))*(J+1)) :
    (2*m+Q+R)*(J+1) ≤ (g+T+7*M+1+5*E)*(J+1)+m := by
  have a := Nat.mul_le_mul_right (J+1) slot
  have b := Nat.mul_le_mul_right (J+1) pay
  simp only [Nat.add_mul,Nat.mul_assoc] at a b pred ⊢
  omega

theorem improved (t : Tree m w) (pack : Packed K t) (d : Fin m)
    (p : Law (Vec m)) (q : Law α) (input : α → Vec m) (fair : Name.Fair p)
    (same : mass p = mass q) (pos : 0 < mass q)
    (law : Name.Close p q input (J*(2*K+1)) e) (err : 4*e ≤ mass q)
    (yes : ∀ a, Accept (eval t) (input a))
    (l : List (Vec m)) (cover : ∀ y, Accept (eval t) y → y ∈ l) (small : l.length ≤ 2^M)
    (slot : 2*m+supply t+excess t ≤ g+(once t).length+2*M+1)
    (x : Vec m) (okX : Accept (eval t) x) :
    (2*m+excess t+(heavy t + credit t))*(J+1) ≤
      (g+cuts t+7*M+1+5*(M*(2*K+1)))*(J+1)+m := by
  classical
  let z := fun a => Classical.choose (yes a)
  let r := fun a => trace t (feed (input a) (z a))
  let u := fun a => Sum.elim (z a) (r a)
  have good (a) : Solves t (feed (input a) (z a)) (r a) :=
    (graph _ _ _).mpr ⟨Classical.choose_spec (yes a),rfl⟩
  have lossBound := mean t d q input u (M*(2*K+1))
    (fun a => (equations _ _).mpr (good a)) l cover small
    (fun a => (firstLoss t pack _ _ _ (good a) l cover small).1)
  have pp := pairing fair same law err u (parameters t) (Extract.complete t)
    _ (stillFresh (mask t) _ (cleanRules t d)) (by
      intro r hr
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
      exact ruleSize t K pack d a ha)
  have count := cancel _ _ _ _ _ _ pos pp lossBound
  have eq : (rules t d).length = (once t).length := by rw [rules,List.length_map,sizeGuess]
  rw [List.length_map,eq] at count
  obtain ⟨v,a,ha⟩ := (acceptance t x).mp okX
  have a1 := looseBound t x v a ha l cover small
  have a2 := (firstLoss t pack x v a ha l cover small).1
  have pay := Nat.le_trans (Savings.aggregate t pack d)
    (Nat.add_le_add (Nat.le_refl _) (Nat.le_trans a1 (Nat.add_le_add (Nat.le_refl _) a2)))
  have bnd : (once t).length ≤ m :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)
  exact addCredit _ _ _ _ _ _ _ _ _ _ _ slot bnd pay count

theorem gapCredit {a : Index m n} {f : (Source m w → Bool) → Bool}
    (c : Circuit _ g f) (v : Gap a L s f) (room : n+s+2 ≤ 2^h)
    (budget : reserve b ≤ L) (positive : 0 < n) (pk : 0 < K)
    (distance : 4 * (Inner.pairs (J*(2*K+1)) * (n + omitCountFor n L b * 2^b)) ≤ n*2^b) :
    ∃ t : Tree m w, eval t = f ∧ Packed K t ∧ size t ≤ g ∧ cuts t*K ≤ g ∧
      (2*m+excess t+(heavy t + credit t))*(J+1) ≤
       (g+cuts t+7*bits s h+1+5*(bits s h*(2*K+1)))*(J+1)+m := by
  obtain ⟨t,eq,p,j,k,_,slot,_⟩ := gapForest c v room K pk
  subst f
  obtain ⟨fair,same,pos,yes,law,rel⟩ := yesLaw v budget positive (J*(2*K+1))
  have err : 4*deviation m n b (omitCountFor n L b) (J*(2*K+1)) ≤ mass (sampled m n b) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos positive (Nat.pow_pos (by decide : 0 < 2) (n:=b)))
    rw [Nat.mul_assoc,rel,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ distance
  refine ⟨t,rfl,p,j,k,?_⟩
  exact improved t p (a.slot (fun _ => false)) _ _ _ fair same pos law err yes _
    (Inner.cover v) (smallWords a room) slot _ (nonemptyGap v)

end Sparse.Strong
#print axioms Sparse.Strong.mean
#print axioms Sparse.Strong.addCredit
#print axioms Sparse.Strong.improved
#print axioms Sparse.Strong.gapCredit
