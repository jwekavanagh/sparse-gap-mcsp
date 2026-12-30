import Reduction

namespace Sparse.Stage
open Sparse.Pack Sparse.Cut Sparse.Elim Sparse.Cascade
open scoped Classical
variable {n w : Nat} {t : Chain (Source n w)}

structure Tariff (t : Chain (Source n w)) where
  free : Label t → Prop
  u : View (Label t) (Label t) n free
  hs : List (Guard (Label t))
  rest : List (Label t)
  req : Label t → Nat

variable (a : Tariff t) (tip : Label t → Write (Label t) → Nat)

noncomputable def unknowns (i : Label t) :=
  decide (regular t a.u i ∨ reducedPrice t a.u a.hs a.rest a.req i)

noncomputable def unpaid (v : Write (Label t)) :=
  (Cut.leaves v.item.2).filter (unknowns a)

noncomputable def priceAt (v : Write (Label t)) :=
  price (labels t) (ticket t a.u a.hs a.rest a.req tip) v

theorem discountLimit (v : Write (Label t)) : (priceAt a tip v).discount ≤ 1 := by
  have h : (priceAt a tip v).discount ≤ charge (fun _ => 1) [v] := by
    rw [← diagonalMarks (labels t)]
    apply sumMono
    intro i
    have e := atomOne (i:=i) (f:=fun _ => 1) rfl
    simp only [ticket,e]
    split <;> first | exact Nat.zero_le _ | split <;> simp
  apply Nat.le_trans h
  cases e : v.target <;> simp [charge,Stage.targets,e]

theorem totalTickets (v : Write (Label t)) (valid : Valid Prod.snd v) :
    (priceAt a tip v).full + (priceAt a tip v).discount = (unpaid a v).length := by
  let f := fun j => if unknowns a j then 1 else 0
  have eq (i : Label t) :
      (ticket t a.u a.hs a.rest a.req tip i v).full +
      (ticket t a.u a.hs a.rest a.req tip i v).discount = weight (atLabel f i) v.item.2 := by
    have h : consumers Prod.snd (atom i) [v] + charge (atom i) [v] = weight (atom i) v.item.2 := by
      simpa using pay Prod.snd (atom i) [v] (by simpa using valid)
    by_cases e : regular t a.u i ∨ reducedPrice t a.u a.hs a.rest a.req i
    · rw [atomOne (show f i = 1 by simp [f,unknowns,e])]
      simp only [ticket]
      split
      · omega
      · rename_i k
        simp [e.resolve_left k,h]
    rw [atomZero (show f i = 0 by simp [f,unknowns,e])]
    simp [ticket,(not_or.mp e).1,(not_or.mp e).2,zeroWeight]
  unfold priceAt price
  dsimp only
  rw [← Stage.add]
  simp only [eq]
  rw [diagonalWeight,← Extract.leafWeight]
  unfold unpaid
  generalize Cut.leaves v.item.2 = l
  induction l with
  | nil => rfl
  | cons i l ih => cases e : unknowns a i <;> simp [f,e,Nat.add_comm] at ih ⊢ <;> omega

theorem bonusPaid (v : Write (Label t)) (valid : Valid Prod.snd v) (i : Label t)
    (h : unpaid a v = [i]) (reg : regular t a.u i) (bonus : tip i v = 1) :
    covered (priceAt a tip v) := by
  have mem : i ∈ Cut.leaves v.item.2 :=
    (List.mem_filter.mp (show i ∈ unpaid a v by simp [h])).1
  have pos : 0 < weight (atom i) v.item.2 := Extract.used _ _ mem
  have x : consumers Prod.snd (atom i) [v] + charge (atom i) [v] = weight (atom i) v.item.2 := by
    simpa using pay Prod.snd (atom i) [v] (by simpa using valid)
  refine ⟨discountLimit a tip v,.inr ⟨?_,?_⟩⟩
  · apply Nat.le_trans _ (part _ i (fun j => (ticket t a.u a.hs a.rest a.req tip j v).full)
      ((labels t).all i))
    simp [ticket,reg,x]; omega
  apply Nat.le_trans _ (part _ i (fun j => (ticket t a.u a.hs a.rest a.req tip j v).bonus)
    ((labels t).all i))
  simp [ticket,reg,bonus]

end Sparse.Stage
#print axioms Sparse.Stage.discountLimit
#print axioms Sparse.Stage.totalTickets
#print axioms Sparse.Stage.bonusPaid
