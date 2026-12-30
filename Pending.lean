import Allocation

namespace Sparse.Select
open Sparse.Stage Sparse.Elim Sparse.Pack Sparse.Cut Sparse.Affine Sparse.Cascade
open scoped Classical
variable {n w K H B R rounds passes m limit : Nat} {α : Type}
    {q : Law α} {raw : α → Vec n} {y : α → Fin w → Bool}
    {t : Chain (Source n w)} {val : α → Wire t → Bool}
    (z : Layout.Frame t q H B R K raw y val m rounds limit passes)

variable (a : Allocation z) (d : Fin n)

def pending := a.sel ++ a.bad.flatten
def dst (v : Write (Label t)) := (Extract.input t v.item.1).getD d
noncomputable def arg (v : Write (Label t)) := (unpaid (rate z) v).headD v.item.1

theorem relevant (v : Write (Label t)) (hv : v ∈ pending z a) :
    v ∈ z.ws ∧ safe z v := by
  obtain ⟨xs,s,h,ys,p,b⟩ := a.disjoint
  have k := p.mem_iff.mpr (b.subset hv)
  exact ⟨s.subset k,h v k⟩

theorem rawTarget (v : Write (Label t)) (hv : v ∈ pending z a) :
    owner v = Extract.raw t (dst d v) ∧ reads t (dst d v) = 1 ∧
    dst d v ∉ z.seen ∧ z.a.site (dst d v) = .inl (.inl (dst d v)) := by
  obtain ⟨h,b,_⟩ := relevant z a v hv
  have u : v.item ∈ guess t := by rw [← (original z.run).1]; exact List.mem_map_of_mem h
  obtain ⟨eq,f⟩ := Extract.belongs t d _ u
  have e : owner v = Extract.raw t (dst d v) := eq.symm
  have out : dst d v ∉ z.seen := fun g =>
    (of_decide_eq_true b) (e.symm ▸ List.mem_map_of_mem g)
  exact ⟨e,f,out,Classical.byContradiction (fun g => out ((z.ready.used _).mpr g))⟩

theorem destinations : ((pending z a).map (dst d)).Nodup := by
  obtain ⟨xs,s,_,ys,p,b⟩ := a.disjoint
  have k := (original z.run).2.2.sublist (s.map owner)
  have g : ((pending z a).map owner).Nodup := ((p.map owner).nodup_iff.mp k).sublist (b.map owner)
  have e : (pending z a).map owner = ((pending z a).map (dst d)).map (Extract.raw t) := by
    rw [List.map_map]
    exact List.map_congr_left (fun v hv => (rawTarget z a d v hv).1)
  rw [e] at g
  exact g.of_map _ (fun x y h e => h (by rw [e]))

theorem newGate (v : Write (Label t)) (hv : v ∈ a.sel) :
    (∀ j, z.a.site j ≠ arg z v) ∧
    ∃ j, arg z v = .inr j ∧ 2 ≤ degree t j ∧ degree t j ≤ 8 ∧
      1 ≤ consumers Prod.snd (atom (.inr j)) z.ws + charge (atom (.inr j)) z.ws := by
  obtain ⟨i,e,h⟩ := a.promotes v hv
  have eq : arg z v = i := by simp [arg,e]
  rw [eq]
  cases i with
  | inl => contradiction
  | inr j =>
    refine ⟨?_,j,rfl,h.2.1,h.2.2.1,?_⟩
    · intro l g
      have k := h.1
      rw [← g] at k
      simp [rate,Stage.hidden,Layout.view,Layout.hit] at k
    have m := (List.mem_filter.mp (show Sum.inr j ∈ unpaid (rate z) v by simp [e])).1
    have b := (relevant z a v (List.mem_append.mpr (.inl hv))).1
    rw [pay _ _ _ z.run.2.2.2.1]
    exact Nat.le_trans (Extract.used _ _ m) (part (z.ws.map Mark.item) v.item (fun x => weight (atom (Sum.inr (α:=Source n w) j)) x.2)
      (List.mem_map_of_mem b))

theorem distinctArgs : (a.sel.map (arg z)).Nodup := by
  have e : a.sel.map (unpaid (rate z)) = (a.sel.map (arg z)).map (fun i => [i]) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    obtain ⟨i,h,_⟩ := a.promotes v hv
    simp [arg,h]
  have g := a.keys
  rw [e] at g
  exact g.of_map _ (fun x y h e => h (by rw [e]))

end Sparse.Select
#print axioms Sparse.Select.relevant
#print axioms Sparse.Select.rawTarget
#print axioms Sparse.Select.destinations
#print axioms Sparse.Select.newGate
#print axioms Sparse.Select.distinctArgs
