import Sponsor
import Witness

namespace Sparse.Select
open Sparse.Stage Sparse.Elim Sparse.Pack Sparse.Cut Sparse.Affine Sparse.Cascade
open scoped Classical
variable {n w K H B R rounds passes m limit : Nat} {α : Type}
    {q : Law α} {raw : α → Vec n} {y : α → Fin w → Bool}
    {t : Chain (Source n w)} {val : α → Wire t → Bool}
    (z : Layout.Frame t q H B R K raw y val m rounds limit passes)

theorem sumOn {ι : Type} (l : List ι) (f g : ι → Nat) (h : ∀ i ∈ l, f i ≤ g i) :
    Stage.sum l f ≤ Stage.sum l g := by
  induction l with
  | nil => exact .refl
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    exact Nat.add_le_add h.1 (ih h.2)

theorem totalWeight {ι : Type} (v : Universe ι) (g : ι → Nat) (e : Expr ι) :
    weight g e = Stage.sum v.elems (fun i => g i * weight (atom i) e) := by
  rw [← diagonalWeight v]
  unfold Stage.sum
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  induction e with
  | lit j =>
    by_cases h : j = i
    · subst j; simp [weight,atLabel,atom]
    simp [weight,atLabel,atom,h,Ne.symm h]
  | con => simp [weight]
  | inv e ih => exact ih
  | mul e f u v | xor e f u v => simp only [weight,u,v,Nat.mul_add]

theorem pendingLe (a : Allocation z) (f : Write (Label t) → Nat) :
    Stage.sum (pending z a) f ≤ Stage.sum z.ws f := by
  obtain ⟨xs,s,_,ys,p,b⟩ := a.disjoint
  apply Nat.le_trans (Sparse.Split.costSub f _ _ b)
  rw [← Groups.sumPerm (p.map f)]
  exact Sparse.Split.costSub _ _ _ s

noncomputable def reserveFee (fee : Label t → Nat) (i : Label t) := if needed z i then fee i else 0

theorem reuse (a : Allocation z) (fee : Label t → Nat) :
    Stage.sum (pending z a) (fun v => weight (reserveFee z fee) v.item.2) ≤
      9 * Stage.sum (labels t).elems (reserveFee z fee) := by
  apply Nat.le_trans (pendingLe z a _)
  simp only [totalWeight (labels t) (reserveFee z fee)]
  rw [Stage.swap,← Stage.scale]
  apply sumMono
  intro i
  rw [Stage.scale]
  by_cases h : needed z i
  · obtain ⟨j,g,rfl⟩ := List.mem_map.mp h.1
    have v : 2 ≤ degree t j ∧ degree t j ≤ 8 ∧ ∀ l, z.a.site l ≠ .inr j :=
      of_decide_eq_true (List.mem_filter.mp g).2
    rw [Nat.mul_comm 9]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (gateLoad z.run j) (by omega))
  simp [reserveFee,h]

theorem broken (x : Label t → Bool) :
    Stage.sum (labels t).elems
      (reserveFee z (fun i => bit (x i ^^ ev x (formula z i)))) ≤
      mistakes x z.vs + ((z.hs.map Mark.item).filter fun e => !ev x e).length := by
  rw [mistakes,← Witness.sumFlag,← Witness.sumFlag,List.map_map,List.map_map]
  apply sponsor
  · intro i _ v _ e k
    change _ ≤ bit (wrong x v.item)
    rw [wrong,e,k]
    cases x i <;> cases ev x (formula z i) <;> decide
  intro i _ g _ _ e p h
  change _ ≤ bit (!ev x g.item)
  rw [h,ev,peelEval p]
  cases x i <;> cases ev x e <;> decide

end Sparse.Select
#print axioms Sparse.Select.sumOn
#print axioms Sparse.Select.totalWeight
#print axioms Sparse.Select.pendingLe
#print axioms Sparse.Select.reuse
#print axioms Sparse.Select.broken
