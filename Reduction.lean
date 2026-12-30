import UniformBudget

namespace Sparse.Cascade
open Sparse.Stage Sparse.Elim Sparse.Pack Sparse.Cut Sparse.Affine Sparse.Neighborhood Sparse.Assembly
variable {n w K W H B R e M rounds passes m limit loss err : Nat} {α : Type}
    {q : Law α} {raw : α → Vec n} {y : α → Fin w → Bool}
    {t : Chain (Source n w)} {val : α → Wire t → Bool} {f : Law (Vec n)}

/-- The remaining selection problem on a stopped sequence. -/
def Coverage (z : Layout.Frame t q H B R K raw y val m rounds limit passes) (err : Nat) :=
  let u := z.a.view z.sweep z.a.outside
  ∃ ys : List (Write (Label t)), ys.Sublist z.ws ∧
    (once t).length ≤ z.seen.length + ys.length + err ∧
    ∃ tip : Label t → Write (Label t) → Nat,
      (∀ i, regular t u i → Stage.sum ys (tip i) ≤ 1) ∧
      ∀ v ∈ ys, covered (price (labels t) (ticket t u z.hs z.rest (z.a.request z.sweep) tip) v)

theorem reduction (packed : Packed K t) (width : 2*K+1 ≤ W)
    (fair : Name.Fair f) (same : mass f = mass q) (pos : 0 < mass q)
    (hw : H+1 ≤ radius W*W)
    (law : Name.Close f q raw (radius W*W*(H+1)^rounds) e)
    (small : e*2^(radius W*W+1) ≤ mass q)
    (sol : ∀ i, Solves t (feed (raw i) (y i)) (val i))
    (l : List (Fin n → Bool)) (cat : ∀ x, Accept (eval t) x → x ∈ l) (sm : l.length ≤ 2^M)
    (x : Fin n → Bool) (yes : Accept (eval t) x)
    (room : n < rounds*(m+1)) (allow : size t+1 < passes*(limit+1))
    (budget : enough (mass q) n M K W (size t) (cuts t) rounds passes B R e loss)
    (margin : 2*M+1+loss ≤ err)
    (cover : ∀ z : Layout.Frame t q H B R K raw y val m rounds limit passes, Coverage z err) :
    83*n + 37*excess t ≤ 40*size t + 101*err +
      (52*cuts t + 66*(M+cap M (4*K+1) passes+limit)) := by
  obtain ⟨z⟩ := Layout.frame t packed q H B R raw y val m rounds limit passes room allow
  obtain ⟨ys,sub,cnt,tip,one,paid⟩ := cover z
  obtain ⟨⟨a,b⟩,c⟩ := within packed z budget
  have v := z.ready
  have law' : Name.Close f q raw (radius W*W*(H+1)^z.j) e :=
    fun s h => law s (Nat.le_trans h (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt z.early))))
  rw [← Layout.selected v.used (Name.freshSites v.growth).1] at cnt
  have o := layoutBound (loss:=loss) fair same pos hw law' small t packed width z.run z.a z.sweep
    y val sol v.growth (Layout.wasOnce v.used) l cat sm a b x yes ys sub tip one paid err margin cnt
  have := z.few
  omega

end Sparse.Cascade
#print axioms Sparse.Cascade.reduction
