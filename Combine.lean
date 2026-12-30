import GrowthBound
import SweepRefund
import Ledger

namespace Sparse.Cascade
open Sparse.Stage Sparse.Pack Sparse.Cut Sparse.Elim Sparse.Affine Sparse.Neighborhood
variable {n w d M k b : Nat} {η : Type}

/-- Interface between the circuit lists and the price ledger. Every
field is an occurrence count, a classification or a local check. -/
structure Matching (t : Chain (Source n w)) {free : Label t → Prop}
    (u : View (Label t) η n free) (gs hs : List (Guard (Label t))) (vs : List (Write (Label t)))
    (xs : List Entry) (ys : List Prediction) (a : Label t → Nat) (err : Nat) : Prop where
  legal : ∀ x ∈ xs, Legal x
  cover : ∀ y ∈ ys, covered y
  full : sum ys Prediction.full ≤ sum xs Entry.full
  discount : sum ys Prediction.discount ≤ sum xs Entry.discount
  bonus : sum ys Prediction.bonus ≤ sum xs Entry.bonus
  sources : sum xs Entry.supply + load t onlyRaw ≤ surplus t + load t (fun _ => 1)
  count : (once t).length ≤ sum xs Entry.ordinary+sum xs Entry.visible+ys.length+err
  ord : (Pack.twice t).length+sum xs Entry.ordinary =
    ((List.finRange n).filter u.ord).length
  consumerCount : sum xs leaves = consumers id (Stage.hidden u) hs
  targetCount : sum xs targets = charge (Stage.hidden u) hs
  loneCount : sum xs lone = (hs.filter (Stage.lone u)).length
  spentCount : sum xs spent = 40*consumers Prod.snd (Stage.hidden u) vs +
    6*charge (Stage.hidden u) vs
  privateCount : sum xs Entry.refund + gross id a hs + gross Prod.snd a vs = gross id a gs
  unresolved : ∀ z ∈ vs, a z.item.1 ≤ weight (Stage.hidden u) z.item.2

theorem combine (t : Chain (Source n w)) (packed : Packed b t)
    {pool rest : List (Label t)} {free : Label t → Prop}
    {gs hs : List (Guard (Label t))} {ws vs : List (Write (Label t))}
    (r : Run (variableSite t) (first t) (indexed t) gs ws d)
    (s : Sweep d k (remain (variableSite t) (first t)) pool gs free rest hs vs)
    (u : View (Label t) η n free)
    (x : Fin n → Bool) (yes : Accept (eval t) x)
    (l : List (Fin n → Bool)) (cat : ∀ y, Accept (eval t) y → y ∈ l) (sm : l.length ≤ 2^M)
    (xs : List Entry) (ys : List Prediction) (a : Label t → Nat) (loss err : Nat)
    (fits : Matching t u gs hs vs xs ys a err)
    (room : 2*M+1+loss ≤ err)
    (low : 6*((List.finRange n).filter u.ord).length + 12*charge (Stage.hidden u) hs ≤
      27*consumers id (Stage.hidden u) hs + 24*(hs.filter (Stage.lone u)).length + 6*M + 30*loss) :
    83*n + 37*excess t ≤ 40*size t + 101*err + sum xs Entry.extra := by
  have used := usedBound t x yes l M cat sm
  obtain ⟨i,j⟩ := Pack.classify t
  have bound := slotCount b t packed
  have src := fits.sources
  have f := allRefund s r.2.2.1 a (Stage.hidden u) fits.unresolved
  have w := (sweepShape s r.2.2.1).2.1
  have payEq : consumers Prod.snd (Stage.hidden u) vs + charge (Stage.hidden u) vs =
      usedBy (Stage.hidden u) vs := pay _ _ _ w
  apply audit xs ys fits.legal fits.cover fits.full fits.discount fits.bonus _
    n (size t) (Pack.twice t).length (once t).length (excess t) err _ _ fits.count
  all_goals
    try rw [fits.ord,fits.consumerCount,fits.targetCount,fits.loneCount]
    try rw [fits.spentCount]
    have pc := fits.privateCount
    omega

end Sparse.Cascade
#print axioms Sparse.Cascade.combine
