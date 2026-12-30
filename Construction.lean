import MaskError

namespace Sparse.Select
open Sparse.Stage Sparse.Elim Sparse.Pack Sparse.Cut Sparse.Affine Sparse.Cascade
open scoped Classical
variable {n w K H B R rounds passes m limit : Nat} {α : Type}
    {q : Law α} {raw : α → Vec n} {y : α → Fin w → Bool}
    {t : Chain (Source n w)} {val : α → Wire t → Bool}
    (z : Layout.Frame t q H B R K raw y val m rounds limit passes)
variable (a : Allocation z) (d : Fin n)

variable {M : Nat}

theorem rawErrors (packed : Packed K t) (x : α) (sol : Solves t (feed (raw x) (y x)) (val x))
    (l : List (Fin n → Bool)) (cat : ∀ v, Accept (eval t) v → v ∈ l) (sm : l.length ≤ 2^M) :
    Stage.sum z.ws (fun v => bit (Single.differs (sample t raw y val x) (Witness.onceW t) v.item))
      ≤ M + M*(2*K+1) := by
  let u : Extract.Param t → Bool := Sum.elim (y x) (val x)
  have e : Extract.state t (raw x) u = sample t raw y val x := rfl
  have sat : ok (Extract.state t (raw x) u) (forest t) := (equations _ _).mpr sol
  have b := Witness.vary t _ _ sat l cat sm
  rw [e] at b
  have c := (firstLoss t packed _ _ _ sol l cat sm).1
  rw [← (original z.run).1,← Witness.sumFlag,List.map_map] at b
  exact Nat.le_trans b (Nat.add_le_add_left c _)

def missBound (K M passes : Nat) :=
  M + M*(2*K+1) + 18*cap M (4*K+1) passes

theorem sampleErrors (packed : Packed K t) (x : α) (sol : Solves t (feed (raw x) (y x)) (val x))
    (l : List (Fin n → Bool)) (cat : ∀ v, Accept (eval t) v → v ∈ l) (sm : l.length ≤ 2^M) :
    Stage.sum (pending z a) (mismatch z d (maskOf z) x) ≤ missBound K M passes := by
  apply Nat.le_trans (sumOn _ _ _ (oneError z a d packed x))
  rw [Stage.add]
  apply Nat.add_le_add (Nat.le_trans (pendingLe z a _) (rawErrors z packed x sol l cat sm))
  apply Nat.le_trans (reuse z a (penalty z x))
  obtain ⟨⟨ps,ls,_,_,es,sub,b,f⟩,_,v⟩ := certifySweep t z.run z.sweep _ _ _ sol l cat sm
  have c := satCount _ _ _ sub f.sat
  have p := broken z (sample t raw y val x)
  change Stage.sum _ (reserveFee z (penalty z x)) ≤ _ at p
  have g : cap M (4*K+1) z.k ≤ cap M (4*K+1) passes :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt z.short))
  unfold sample at p
  omega

theorem construct (packed : Packed K t) (wide : (2*K+1)*(2*K+1) ≤ H)
    (inc : 81 ≤ B) (cost : mass q * missBound K M passes ≤ R)
    (sol : ∀ x, Solves t (feed (raw x) (y x)) (val x))
    (l : List (Fin n → Bool)) (cat : ∀ v, Accept (eval t) v → v ∈ l) (sm : l.length ≤ 2^M) :
    Nonempty (Filling z a d) := by
  refine ⟨⟨supportOf z,maskOf z,fun v h => Nat.le_trans
    (sizeMask z packed v (relevant z a _ h).1) wide,fun v _ => localMask z v,?_,
    fun v _ => stableMask z v,?_,fun i h => Nat.le_trans (affectsAll z a d i h) inc⟩⟩
  · intro v hv w hw
    have b := rawTarget z a d w hw
    exact avoidRaw z v (relevant z a v hv).1 _ b.2.1 b.2.2.2
  apply Nat.le_trans _ cost
  rw [← constM]
  exact q.mono _ _ (fun x => sampleErrors z a d packed x (sol x) l cat sm)

end Sparse.Select
#print axioms Sparse.Select.rawErrors
#print axioms Sparse.Select.sampleErrors
#print axioms Sparse.Select.construct
