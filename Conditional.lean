import Combine

namespace Sparse.Cascade
open Sparse.Stage
open Sparse.Cut Sparse.Elim Sparse.Pack Sparse.Affine Sparse.Neighborhood Sparse.Assembly
variable {n m w d K M D e loss : Nat} {ι η α : Type}

theorem conditional {j H R B : Nat} {seen : List (Fin n)} {f : Law (Vec n)} {q : Law α} {raw : α → Vec n}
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
    (xs : List Entry) (ys : List Prediction) (a : Label t → Nat) (err : Nat)
    (fits : Matching t u gs hs vs xs ys a err) (room : 2*M+1+loss ≤ err) :
    83*n + 37*excess t ≤ 40*Pack.size t + 101*err + sum xs Entry.extra := by
  have low := fromGrowth (e:=e) (D:=D) (loss:=loss) fair same pos hw law small
    t packed widthBound r s u two v z g source l cat size inc budget failures
  exact combine t packed r s u x yes l cat size xs ys a loss err fits room low

end Sparse.Cascade
#print axioms Sparse.Cascade.conditional
