import Construction

namespace Sparse.Cascade
open Sparse.Stage Sparse.Elim Sparse.Pack Sparse.Cut Sparse.Affine Sparse.Neighborhood Sparse.Assembly
variable {n w K W H B R e M rounds passes m limit loss err : Nat} {α : Type}
    {q : Law α} {raw : α → Vec n} {y : α → Fin w → Bool}
    {t : Chain (Source n w)} {val : α → Wire t → Bool} {f : Law (Vec n)}

open Sparse.Select

theorem coverage (packed : Packed K t) (d : Fin n)
    (wide : (2*K+1)*(2*K+1) ≤ H) (inc : 81 ≤ B) (cost : mass q * missBound K M passes ≤ R)
    (fair : Name.Fair f) (pos : 0 < mass f)
    (support : 2*H+2 ≤ W)
    (law : Name.Close f q raw (W*(H+1)^rounds) e)
    (small : 4*e ≤ mass f)
    (sol : ∀ i, Solves t (feed (raw i) (y i)) (val i))
    (l : List (Fin n → Bool)) (cat : ∀ x, Accept (eval t) x → x ∈ l) (sm : l.length ≤ 2^M)
    (reserve : (2*cuts t+9*m)*mass f + 8*(R+B*Name.allowance n B R e rounds) ≤ err*mass f)
    (z : Layout.Frame t q H B R K raw y val m rounds limit passes) : Coverage z err := by
  obtain ⟨a⟩ := allocate z
  obtain ⟨g⟩ := construct z a d packed wide inc cost sol l cat sm
  exact coveredAll z a d g fair pos support law small reserve

theorem finite (d : Fin n) (packed : Packed K t) (width : 2*K+1 ≤ W)
    (fair : Name.Fair f) (same : mass f = mass q) (pos : 0 < mass q)
    (wide : (2*K+1)*(2*K+1) ≤ H) (inc : 81 ≤ B) (cost : mass q * missBound K M passes ≤ R)
    (hw : 2*H+2 ≤ radius W*W)
    (law : Name.Close f q raw (radius W*W*(H+1)^rounds) e)
    (small : e*2^(radius W*W+1) ≤ mass q)
    (sol : ∀ i, Solves t (feed (raw i) (y i)) (val i))
    (l : List (Fin n → Bool)) (cat : ∀ x, Accept (eval t) x → x ∈ l) (sm : l.length ≤ 2^M)
    (x : Fin n → Bool) (yes : Accept (eval t) x)
    (room : n < rounds*(m+1)) (allow : size t+1 < passes*(limit+1))
    (budget : enough (mass q) n M K W (size t) (cuts t) rounds passes B R e loss)
    (margin : 2*M+1+loss ≤ err)
    (tiny : 4*e ≤ mass q)
    (reserve : (2*cuts t+9*m)*mass q + 8*(R+B*Name.allowance n B R e rounds) ≤ err*mass q) :
    83*n + 37*excess t ≤ 40*size t + 101*err +
      (52*cuts t + 66*(M+cap M (4*K+1) passes+limit)) := by
  rw [← same] at tiny reserve
  exact reduction packed width fair same pos (by omega) law small sol l cat sm x yes room allow
    budget margin (coverage packed d wide inc cost fair (by omega) hw law tiny sol l cat sm reserve)

end Sparse.Cascade
#print axioms Sparse.Cascade.coverage
#print axioms Sparse.Cascade.finite
