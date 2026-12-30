import Joint

namespace Sparse.Select
open Sparse.Stage Sparse.Elim Sparse.Pack Sparse.Cut Sparse.Affine Sparse.Cascade
open scoped Classical
variable {n w K H B R rounds passes m limit : Nat} {α : Type}
    {q : Law α} {raw : α → Vec n} {y : α → Fin w → Bool}
    {t : Chain (Source n w)} {val : α → Wire t → Bool}
    (z : Layout.Frame t q H B R K raw y val m rounds limit passes)

def needed (i : Label t) := i ∈ z.a.pool ∧ unknowns (rate z) i = false

def fromSlot (i : Label t) (e : Expr (Label t)) :=
  (∃ v ∈ z.vs, v.item.1 = i ∧ v.item.2 = e) ∨
  (∃ g ∈ z.hs, g.target = some i ∧ ∃ s, Peel i g.item s ∧ e = .inv s)

theorem candidate (i : Label t) (h : needed z i) :
    ∃ e, fromSlot z i e ∧ weight (Stage.hidden (rate z).u) e = 0 := by
  obtain ⟨inP,no⟩ := h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp inP
  have spec : 2 ≤ degree t j ∧ degree t j ≤ 8 ∧ ∀ l, z.a.site l ≠ .inr j :=
    of_decide_eq_true (List.mem_filter.mp hj).2
  have hidden : Stage.hidden (rate z).u (.inr j) = 1 := z.a.unseen z.sweep spec.2.2
  have out : ¬reducedPrice t (rate z).u z.hs z.rest (rate z).req (.inr j) := by
    intro yes
    have k : unknowns (rate z) (.inr j) = true := decide_eq_true (Or.inr yes)
    simp [no] at k
  by_cases b : charge (atom (.inr j)) (singlesOnly (rate z).u z.hs) = 0
  · by_cases a : ∃ v ∈ z.vs, v.item.1 = .inr j ∧ weight (Stage.hidden (rate z).u) v.item.2 = 0
    · obtain ⟨v,g,e,k⟩ := a
      exact ⟨_,.inl ⟨v,g,e,rfl⟩,k⟩
    exfalso
    apply out
    refine ⟨hidden,spec.1,spec.2.1,?_⟩
    by_cases ex : Sum.inr j ∈ z.rest ∧ countAt z.hs (.inr j) ≤ 1
    · exact .inr ex
    left
    change z.a.request z.sweep (.inr j) = 1
    simp only [Layout.request]
    split
    · rfl
    rename_i bad
    exfalso
    apply bad
    refine ⟨List.mem_map.mpr ⟨j,hj,rfl⟩,b,ex,?_⟩
    intro v hv e
    have k : weight (Stage.hidden (rate z).u) v.item.2 ≠ 0 := fun g => a ⟨v,hv,e,g⟩
    change 1 ≤ weight (Stage.hidden (rate z).u) v.item.2
    omega
  have u : Sum.inr j ∈ Stage.targets (singlesOnly (rate z).u z.hs) := by
    apply Classical.byContradiction
    intro ne
    apply b
    unfold Stage.charge
    have k := List.map_congr_left (l:=Stage.targets (singlesOnly (rate z).u z.hs))
      (f:=atom (Sum.inr j)) (g:=fun _ => 0) (fun i hi => by
        have d : i ≠ Sum.inr j := fun e => ne (e ▸ hi)
        simp [atom,d])
    rw [k,nilCost]
  obtain ⟨g,hg,e⟩ := List.mem_filterMap.mp u
  obtain ⟨m,q⟩ := List.mem_filter.mp hg
  obtain ⟨s,h⟩ := (sweepShape z.sweep z.run.2.2.1).1 g m _ e
  refine ⟨.inv s,.inr ⟨g,m,e,s,h,rfl⟩,?_⟩
  have k : weight (Stage.hidden (rate z).u) g.item = 1 :=
    of_decide_eq_true ((Bool.and_eq_true _ _).mp q).2
  have := peelCost h (Stage.hidden (rate z).u)
  change weight (Stage.hidden (rate z).u) g.item = _ at this
  rw [weight]
  omega

noncomputable def formula (i : Label t) : Expr (Label t) :=
  if h : needed z i then Classical.choose (candidate z i h) else .con false

theorem supplied (i : Label t) (h : needed z i) :
    fromSlot z i (formula z i) ∧ weight (Stage.hidden (rate z).u) (formula z i) = 0 := by
  rw [formula,dite_eq_left h]
  exact Classical.choose_spec (candidate z i h)

end Sparse.Select
#print axioms Sparse.Select.candidate
#print axioms Sparse.Select.supplied
