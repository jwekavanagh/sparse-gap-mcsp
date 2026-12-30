import SweepBound
import Growth

namespace Sparse.Stage
open Sparse.Cut Sparse.Elim Sparse.Pack Sparse.Affine Sparse.Neighborhood Sparse.Assembly
variable {n m w d K M D e loss : Nat} {ι η α : Type}

theorem fromGrowth {j H R B : Nat} {seen : List (Fin n)} {f : Law (Vec n)} {q : Law α} {raw : α → Vec n}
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
    (failures : (mass q*cap M d k + Name.allowance n B R e j*D) * 2^(K+1) ≤ mass q * loss) :
    6*((List.finRange n).filter u.ord).length + 12*Stage.charge (Stage.hidden u) hs ≤
      27*consumers id (Stage.hidden u) hs + 24*(hs.filter (lone u)).length + 6*M + 30*loss := by

  obtain ⟨x,ed,c,sub,agree,h⟩ := Name.closeAfter g fair hw law
  refine fromSweep (D:=D) (loss:=loss) fair same pos c small t packed widthBound
    r s u two v z ed ?_ l cat size (fun a i hi => (agree a i hi).symm)
      (fun a i hi => inc i (sub a hi)) ?_ ?_
  · intro i
    obtain ⟨y,a,k,p⟩ := source i
    exact ⟨raw i,y,a,k,p⟩
  · apply Nat.le_trans _ budget
    have h' := Nat.mul_le_mul_left D h
    exact Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_right K
        (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.le_refl _) h'))) (Nat.le_refl _))
      (Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left K h')))
  · exact Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right D h))) failures

end Sparse.Stage
#print axioms Sparse.Stage.fromGrowth
