import TestVolume

namespace Sparse.Stage
open Sparse.Elim Sparse.Pack Sparse.Cut Sparse.Affine Sparse.Neighborhood Sparse.Assembly
variable {n w K W H B R e M rounds passes m limit loss : Nat} {α : Type}
    {q : Law α} {raw : α → Vec n} {y : α → Fin w → Bool}
    {t : Chain (Source n w)} {val : α → Wire t → Bool}

def enough (mass n M K W G C rounds passes B R e loss : Nat) :=
  let A := Name.allowance n B R e rounds
  let P := cap M (4*K+1) passes
  let T := ((G+C+2)*(4*K+1)^passes)*(2*(2*K+1)+1)
  (mass*M + 2*(mass*P) + 8*A)*amplification W*W + mass*P +
    2*(T*(W*e)+W*(8*A)) ≤ mass*loss ∧ (mass*P + A*8)*2^(W+1) ≤ mass*loss

theorem allowanceMono {i j : Nat} (h : i ≤ j) :
    Name.allowance n B R e i ≤ Name.allowance n B R e j := by
  induction h with
  | refl => exact .refl
  | step h ih => simp only [Name.allowance,Nat.add_mul,Nat.one_mul]; omega

theorem within (p : Packed K t) (z : Layout.Frame t q H B R K raw y val m rounds limit passes)
    (h : enough (mass q) n M K W (size t) (cuts t) rounds passes B R e loss) :
    let A := Name.allowance n B R e z.j
    let P := cap M (4*K+1) z.k
    let T := 2*bill (hidden (z.a.view z.sweep z.a.outside)) (z.hs.map Mark.item)+z.hs.length
    ((mass q*M + 2*(mass q*P) + 8*A)*amplification W*W + mass q*P +
      2*(T*(W*e)+W*(8*A)) ≤ mass q*loss ∧
      (mass q*P + A*8)*2^(W+1) ≤ mass q*loss) ∧ P ≤ cap M (4*K+1) passes := by
  dsimp only
  have a := allowanceMono (n:=n) (B:=B) (R:=R) (e:=e) (Nat.le_of_lt z.early)
  have c : cap M (4*K+1) z.k ≤ cap M (4*K+1) passes :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt z.short))
  have mc := Nat.mul_le_mul_left (mass q) c
  have b := volume p z.run z.sweep (z.a.view z.sweep z.a.outside)
  have f := Nat.pow_le_pow_right (show 0 < 4*K+1 by omega) z.short
  have g := Nat.le_trans b (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ f))
  refine ⟨⟨Nat.le_trans ?_ h.1,Nat.le_trans ?_ h.2⟩,c⟩
  · exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ mc) _)
        (Nat.mul_le_mul_left _ a)))) mc)
      (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ g)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a))))
  exact Nat.mul_le_mul_right _ (Nat.add_le_add mc (Nat.mul_le_mul_right _ a))

end Sparse.Stage
#print axioms Sparse.Stage.allowanceMono
#print axioms Sparse.Stage.within
