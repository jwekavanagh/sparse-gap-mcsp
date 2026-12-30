import Tickets

namespace Sparse.Cascade
open Sparse.Stage
open Sparse.Cut Sparse.Elim Sparse.Pack Sparse.Affine Sparse.Neighborhood Sparse.Assembly
variable {n m w d K M D e loss : Nat} {ι η α : Type}

theorem pricedBound {j H R B : Nat} {seen : List (Fin n)} {f : Law (Vec n)} {q : Law α} {raw : α → Vec n}
    (fair : Name.Fair f) (same : mass f = mass q) (pos : 0 < mass q)
    (hw : H+1 ≤ radius K*K)
    (law : Name.Close f q raw (radius K*K*(H+1)^j) e)
    (small : e * 2^(radius K*K+1) ≤ mass q)
    (t : Chain (Source n w)) {k b : Nat} (packed : Packed b t) (widthBound : 2*b+1 ≤ K)
    {pool rest : List (Label t)} {free : Label t → Prop}
    {gs hs : List (Guard (Label t))} {ws vs : List (Write (Label t))}
    (r : Run (variableSite t) (first t) (indexed t) gs ws d)
    (s : Sweep d k (remain (variableSite t) (first t)) pool gs free rest hs vs)
    (u : View (Label t) η n free)
    (two : ∀ i, u.ord i = true → bill (Stage.point u i) (gs.map Mark.item) ≤ 2)
    (v : α → Vec n) (z : α → η → Bool) (g : Name.Growth q H B R raw j seen v)
    (source : ∀ i, ∃ y a, Solves t (feed (raw i) y) a ∧ state u (v i) (z i) = env t (raw i) y a)
    (l : List (Fin n → Bool)) (cat : ∀ y, Accept (eval t) y → y ∈ l) (size : l.length ≤ 2^M)
    (inc : ∀ i, i ∈ seen → bill (Stage.point u i) (gs.map Mark.item) ≤ D)
    (budget : (mass q*M + 2*(mass q*cap M d k) + D*Name.allowance n B R e j) *
      amplification K * K + mass q*cap M d k +
      2 * ((2*bill (Stage.hidden u) (hs.map Mark.item)+hs.length)*(K*e) +
        K*(D*Name.allowance n B R e j)) ≤ mass q * loss)
    (failures : (mass q*cap M d k + Name.allowance n B R e j*D) * 2^(K+1) ≤ mass q * loss)

    (x : Fin n → Bool) (yes : Accept (eval t) x)
    (nd : pool.Nodup) (eligible : ∀ i ∈ pool, remain (variableSite t) (first t) i)
    (req : Label t → Nat) (policy : Policy t u ws hs pool rest req)
    (ys : List (Write (Label t))) (sub : ys.Sublist ws)
    (tip : Label t → Write (Label t) → Nat)
    (one : ∀ i, regular t u i → Stage.sum ys (tip i) ≤ 1)
    (paid : ∀ y ∈ ys, covered (price (labels t) (ticket t u hs rest req tip) y))
    (err : Nat) (room : 2*M+1+loss ≤ err)
    (count : (once t).length ≤ Stage.sum (labels t).elems (nameCount t u) + ys.length + err)
    (ord : (Pack.twice t).length + Stage.sum (labels t).elems (lowName t u gs) =
      ((List.finRange n).filter u.ord).length)
    (unresolved : ∀ a ∈ vs, req a.item.1 ≤ weight (Stage.hidden u) a.item.2) :
    83*n + 37*excess t ≤ 40*Pack.size t + 101*err +
      (52*cuts t + 66*(M+cap M d k+waiting rest hs)) := by
  let row := fun i => Classical.choose (priceRows packed r s policy i)
  have good (i) : Priced t u gs hs ws vs rest req i (row i) :=
    Classical.choose_spec (priceRows packed r s policy i)
  have fees (i) := ticketLimit r.2.2.2.1 sub (good i) tip (one i)
  have limit := sweepShape s r.2.2.1
  have cnt : (once t).length ≤ Stage.sum (labels t).elems (fun i => (row i).ordinary) +
      Stage.sum (labels t).elems (fun i => (row i).visible) + ys.length + err := by
    rw [← Stage.add]
    simp only [(good _).count]
    exact count
  have fit := matching t u gs hs vs req err row ys (ticket t u hs rest req tip)
    r.2.2.1 limit.1 limit.2.1 (fun i => (good i).detail) (fun i => (good i).supply)
    paid (fun i => (fees i).1) (fun i => (fees i).2.1) (fun i => (fees i).2.2)
    cnt (by simpa only [(good _).ordinary] using ord) unresolved
  obtain ⟨y,a,h⟩ := (acceptance t x).mp yes
  have cert := (certifySweep t r s x y a h l cat size).1
  have extra := extraTotal s nd eligible cert row (fun i => (good i).extra)
  have main := conditional (e:=e) (D:=D) (loss:=loss) fair same pos hw law small
    t packed widthBound r s u two v z g source l cat size inc budget failures
    x yes _ _ req err fit room
  exact Nat.le_trans main (Nat.add_le_add_left extra _)

end Sparse.Cascade
#print axioms Sparse.Cascade.pricedBound
