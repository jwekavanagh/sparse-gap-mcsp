import Filling

namespace Sparse.Select
open Sparse.Stage Sparse.Elim Sparse.Pack Sparse.Cut Sparse.Affine Sparse.Cascade
open scoped Classical
variable {n w K H B R rounds passes m limit : Nat} {α : Type}
    {q : Law α} {raw : α → Vec n} {y : α → Fin w → Bool}
    {t : Chain (Source n w)} {val : α → Wire t → Bool}
    (z : Layout.Frame t q H B R K raw y val m rounds limit passes)
variable (a : Allocation z) (d : Fin n)
variable (f : Filling z a d)

theorem pendingSel {v : Write (Label t)} (h : v ∈ a.sel) : v ∈ pending z a :=
  List.mem_append.mpr (.inl h)

noncomputable def promote : Layout.Batch z.a H where
  promo := {
    keys := a.sel.map (dst d)
    distinct := (destinations z a d).sublist ((List.sublist_append_left _ _).map _)
    mask := fun i => f.mask (pick z a d i)
    sites := fun i => f.sites (pick z a d i)
    small := fun _ h => f.width _ (pendingSel z a (picked z a d h).1)
    reads := fun _ h => f.loc _ (pendingSel z a (picked z a d h).1)
    fresh := by
      intro i hi j hj
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj
      exact f.fresh _ (pendingSel z a (picked z a d hi).1) _ (pendingSel z a hv)
  }
  next := fun i => arg z (pick z a d i)
  unique := by
    intro i hi j hj e
    obtain ⟨u,b⟩ := picked z a d hi
    obtain ⟨v,c⟩ := picked z a d hj
    exact b.symm.trans ((congrArg (dst d) (uniqueImage (distinctArgs z a) u v e)).trans c)
  fresh := fun _ h => (newGate z a _ (picked z a d h).1).1
  target := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    have k := rawTarget z a d v (pendingSel z a hv)
    exact ⟨k.2.2.2,k.2.1⟩
  gate := fun _ h => (newGate z a _ (picked z a d h).1).2

theorem filterSum {β : Type} (l : List β) (g : β → Bool) :
    (l.filter g).length = Stage.sum l (fun i => bit (g i)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change ((i::l).filter g).length = bit (g i) + Stage.sum l _
    cases e : g i <;> simp [e,bit,ih,Nat.add_comm]

theorem goodBatch : Layout.OK q B R raw y val z.seen (promote z a d f) := by
  constructor
  · apply Nat.le_trans _ f.errors
    apply q.mono
    intro x
    apply Nat.le_trans _ (Sparse.Split.costSub (mismatch z d f.mask x) _ _
      (List.sublist_append_left a.sel a.bad.flatten))
    apply Nat.le_of_eq
    simp only [Name.cost,promote,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v hv
    rw [recovered z a d v hv]
    rfl
  intro i hi
  apply Nat.le_trans _ (f.bound i hi)
  apply Nat.le_trans _ (Sparse.Split.costSub (markSite d f.sites i) _ _
    (List.sublist_append_left a.sel a.bad.flatten))
  apply Nat.le_of_eq
  rw [filterSum]
  simp only [Stage.sum,promote,List.map_map,Function.comp_def,Name.readsAt]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  simp [recovered z a d v hv,markSite]

include f in
theorem smallBatch : a.sel.length ≤ m := by
  have h := z.terminal _ (goodBatch z a d f)
  simpa [promote] using h

end Sparse.Select
#print axioms Sparse.Select.pendingSel
#print axioms Sparse.Select.filterSum
#print axioms Sparse.Select.goodBatch
#print axioms Sparse.Select.smallBatch
