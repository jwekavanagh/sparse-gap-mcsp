import NamePool

namespace Sparse.Cascade
open Sparse.Stage
open scoped Classical
open Sparse.Cut Sparse.Elim Sparse.Pack Sparse.Affine Sparse.Neighborhood Sparse.Assembly
variable {n m w d K M D e loss : Nat} {ι η α : Type}

theorem layoutBound {j H R B : Nat} {seen : List (Fin n)} {f : Law (Vec n)} {q : Law α} {raw : α → Vec n}
    (fair : Name.Fair f) (same : mass f = mass q) (pos : 0 < mass q)
    (hw : H+1 ≤ radius K*K)
    (law : Name.Close f q raw (radius K*K*(H+1)^j) e)
    (small : e * 2^(radius K*K+1) ≤ mass q)
    (t : Chain (Source n w)) {k b : Nat} (packed : Packed b t) (widthBound : 2*b+1 ≤ K)
    {rest : List (Label t)} {free : Label t → Prop}
    {gs hs : List (Guard (Label t))} {ws vs : List (Write (Label t))}
    (r : Run (variableSite t) (first t) (indexed t) gs ws d)
    (a : Layout t ws)
    (s : Sweep d k (remain (variableSite t) (first t)) a.pool gs free rest hs vs)
    (y : α → Fin w → Bool) (bval : α → Wire t → Bool)
    (sol : ∀ i, Solves t (feed (raw i) (y i)) (bval i))
    (g : Name.Growth q H B R raw j seen
      (fun i l => env t (raw i) (y i) (bval i) (a.site l)))
    (edit : ∀ l ∈ seen, reads t l = 1)
    (l : List (Fin n → Bool)) (cat : ∀ y, Accept (eval t) y → y ∈ l) (size : l.length ≤ 2^M)
    (budget : (mass q*M + 2*(mass q*cap M d k) + 8*Name.allowance n B R e j) *
      amplification K * K + mass q*cap M d k +
      2 * ((2*bill (Stage.hidden (a.view s a.outside)) (hs.map Mark.item)+hs.length)*(K*e) +
        K*(8*Name.allowance n B R e j)) ≤ mass q * loss)
    (failures : (mass q*cap M d k + Name.allowance n B R e j*8) * 2^(K+1) ≤ mass q * loss)

    (x : Fin n → Bool) (yes : Accept (eval t) x)
    (ys : List (Write (Label t))) (sub : ys.Sublist ws)
    (tip : Label t → Write (Label t) → Nat)
    (one : ∀ i, regular t (a.view s a.outside) i → Stage.sum ys (tip i) ≤ 1)
    (paid : ∀ y ∈ ys, covered (price (labels t) (ticket t (a.view s a.outside) hs rest (a.request s) tip) y))
    (err : Nat) (room : 2*M+1+loss ≤ err)
    (count : (once t).length ≤
      ((List.finRange n).filter (fun i => decide (reads t i = 1 ∧ a.site i ≠ .inl (.inl i)))).length +
        ys.length + err) :
    83*n + 37*excess t ≤ 40*Pack.size t + 101*err +
      (52*cuts t + 66*(M+cap M d k+waiting rest hs)) := by
  obtain ⟨cnt,ord⟩ := a.counted s a.outside
  rw [← cnt] at count
  exact pricedBound (e:=e) (D:=8) (loss:=loss) fair same pos hw law small
    t packed widthBound r s (a.view s a.outside) (a.two s a.outside r) _
    (fun i => env t (raw i) (y i) (bval i)) g
    (fun i => ⟨y i,bval i,sol i,a.restore s a.outside _⟩) l cat size
    (fun i h => a.incidence s a.outside r i (edit i h)) budget failures x yes
    a.distinct a.eligible (a.request s) (a.policy s) ys sub tip one paid err room
    count ord (a.saved s)

end Sparse.Cascade
#print axioms Sparse.Cascade.layoutBound
