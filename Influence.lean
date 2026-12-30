import Expansion

namespace Sparse.Select
open Sparse.Stage Sparse.Elim Sparse.Pack Sparse.Cut Sparse.Affine Sparse.Cascade
open scoped Classical
variable {n w K H B R rounds passes m limit : Nat} {α : Type}
    {q : Law α} {raw : α → Vec n} {y : α → Fin w → Bool}
    {t : Chain (Source n w)} {val : α → Wire t → Bool}
    (z : Layout.Frame t q H B R K raw y val m rounds limit passes)
variable (a : Allocation z) (d : Fin n)

noncomputable def indirect (i : Fin n) (j : Label t) :=
  weight (atom (z.a.site i)) (formula z j)

theorem affectsOne (i : Fin n) (hi : i ∈ z.seen) (v : Write (Label t)) (hv : v ∈ pending z a) :
    markSite d (supportOf z) i v ≤ hits (z.a.site i) v +
      weight (reserveFee z (indirect z i)) v.item.2 := by
  have e : i ≠ dst d v := fun k => (rawTarget z a d v hv).2.2.1 (k ▸ hi)
  by_cases h : i ∈ supportOf z v
  · rw [markSite,bit,ite_eq_left (decide_eq_true (List.mem_cons_of_mem _ h))]
    obtain ⟨j,b,c⟩ := List.mem_filterMap.mp h
    have g : z.a.lookup j = .inl i := by cases k : z.a.lookup j <;> simp [coord,k] at c <;> simp [c]
    have y := z.a.inv g
    subst j
    obtain ⟨l,m,r⟩ := List.mem_flatMap.mp b
    by_cases u : needed z l
    · apply Nat.le_trans _ (Nat.le_add_left _ _)
      rw [← Extract.leafWeight]
      apply Nat.le_trans _ (part _ _ _ m)
      rw [reserveFee,ite_eq_left u]
      have w : z.a.site i ∈ Cut.leaves (formula z l) := by simpa [readList,u] using r
      exact Extract.used _ _ w
    have eq : z.a.site i = l := by simpa [readList,u] using r
    subst l
    exact Nat.le_trans (Extract.used _ _ m) (Nat.le_add_right _ _)
  simp [markSite,h,e,bit]

theorem affectsAll (i : Fin n) (hi : i ∈ z.seen) :
    Stage.sum (pending z a) (markSite d (supportOf z) i) ≤ 81 := by
  apply Nat.le_trans (sumOn _ _ _ (affectsOne z a d i hi))
  rw [Stage.add]
  have h : Stage.sum z.ws (hits (z.a.site i)) ≤ 9 := by
    obtain ⟨_,j,b,_,k,_⟩ := (z.a.spec i).resolve_left ((z.ready.used i).mp hi)
    rw [b]
    exact Nat.le_trans (gateLoad z.run j) (by omega)
  have u : Stage.sum (labels t).elems (reserveFee z (indirect z i)) ≤ 8 := by
    apply Nat.le_trans (volumeFormula z (atom (z.a.site i)))
    have f := z.a.incidence z.sweep z.a.outside z.run i (Layout.wasOnce z.ready.used i hi)
    rw [Layout.pointEq] at f
    exact f
  exact Nat.le_trans (Nat.add_le_add (Nat.le_trans (pendingLe z a _) h)
    (Nat.le_trans (reuse z a _) (Nat.mul_le_mul_left _ u))) (by decide)

end Sparse.Select
#print axioms Sparse.Select.affectsOne
#print axioms Sparse.Select.affectsAll
