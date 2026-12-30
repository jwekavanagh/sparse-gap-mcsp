import Settlement

namespace Sparse.Stage
open Sparse.Elim Sparse.Cut Sparse.Cascade
open scoped Classical
variable {ι η : Type} {n : Nat} {gs hs : List (Guard ι)} {vs : List (Write ι)}
    {free : ι → Prop} {pool rest : List ι} {u : View ι η n free}
    {req : ι → Nat} {i : ι} {a : Slots} {r s : Nat}

theorem shownDetail (e : hidden u i = 0) (zero : req i = 0)
    (row : Entry) (l : Legal row) (emp : row.slots = empty) (refund : row.refund = 0) :
    Detail u gs hs vs req i row := by
  refine ⟨l,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [emp,empty,atomZero e,atomZero zero,gross,charge,consumers,Pack.zeroWeight,
      nilCost,Function.comp_def,refund]

theorem smallRoot (h : Account u gs hs vs pool rest i a)
    (eligible : i ∈ pool) (fan : 2 ≤ r) (owner : s + charge (atom i) gs = 1)
    (out : consumers id (atom i) gs ≤ r)
    (rule : if i ∈ rest ∧ countAt hs i ≤ 1 then req i = 0
            else if a.lone = 0 then req i = 1 ∨ req i = 0 else req i = 0) :
    ∃ row, Detail u gs hs vs req i row ∧ row.supply = r-1 ∧
      row.extra = (if i ∈ rest ∧ countAt hs i ≤ 1 then 66 else 0) ∧
      (req i = 1 ∨ (i ∈ rest ∧ countAt hs i ≤ 1) → row.full = r-consumers id (atom i) gs ∧ row.discount = s) ∧
      row.ordinary = 0 ∧ row.visible = 0 := by
  rw [← h.rootsEq] at owner
  rw [← h.usesEq] at out ⊢
  by_cases ex : i ∈ rest ∧ countAt hs i ≤ 1
  · rw [ite_eq_left ex] at rule ⊢
    exact ⟨_,h.detail req _ rfl (.exception a r s fan owner out h.bound) (.inl ⟨rule,rfl⟩),
      rfl,rfl,fun _ => ⟨rfl,rfl⟩,rfl,rfl⟩
  rw [ite_eq_right ex] at rule ⊢
  have done := (h.status eligible).resolve_left ex
  by_cases zero : req i = 0
  · exact ⟨_,h.detail req _ rfl (.known a r s fan owner out h.bound done) (.inl ⟨zero,rfl⟩),
      rfl,rfl,fun b => by have := b.resolve_right ex; omega,rfl,rfl⟩
  split at rule
  · rename_i m
    exact ⟨_,h.detail req _ rfl (.unknown a r s fan owner out done m)
      (.inr ⟨rule.resolve_right zero,rfl⟩),rfl,rfl,fun _ => ⟨rfl,rfl⟩,rfl,rfl⟩
  exact False.elim (zero rule)

theorem bigRoot (h : Account u gs hs vs pool rest i a) (zero : req i = 0)
    (fan : 9 ≤ r) (owner : s + charge (atom i) gs = 1)
    (out : consumers id (atom i) gs ≤ r) :
    Detail u gs hs vs req i ⟨a,r-1,r-consumers id (atom i) gs+s,0,1,0,0,0,0⟩ := by
  rw [← h.rootsEq] at owner
  rw [← h.usesEq] at out ⊢
  exact h.detail req _ rfl (.large a r s fan owner out h.bound) (.inl ⟨zero,rfl⟩)

theorem external (h : Account u gs hs vs pool rest i a) (zero : req i = 0)
    (owner : charge (atom i) gs = 0) (out : consumers id (atom i) gs ≤ r) :
    ∃ row, Detail u gs hs vs req i row ∧ row.supply = r ∧ row.extra = 0 ∧
      (2 ≤ r → row.full = r-consumers id (atom i) gs ∧ row.bonus = 1) ∧
      row.ordinary = 0 ∧ row.visible = 0 := by
  rw [← h.rootsEq] at owner
  rw [← h.usesEq] at out ⊢
  by_cases fan : 2 ≤ r
  · exact ⟨_,h.detail req _ rfl (.witness a r fan owner out h.bound) (.inl ⟨zero,rfl⟩),
      rfl,rfl,fun _ => ⟨rfl,rfl⟩,rfl,rfl⟩
  by_cases one : r = 1
  · exact ⟨_,h.detail req _ rfl (.single a owner (by omega) h.bound) (.inl ⟨zero,rfl⟩),
      one.symm,rfl,fun b => by omega,rfl,rfl⟩
  have eq : r = 0 := by omega
  have x : a = empty := by
    have b := h.bound
    cases a
    simp only [roots,uses,empty] at owner out b ⊢
    congr <;> omega
  subst a
  exact ⟨_,h.detail req _ rfl .silent (.inl ⟨zero,rfl⟩),eq.symm,rfl,fun b => by omega,rfl,rfl⟩

end Sparse.Stage
#print axioms Sparse.Stage.shownDetail
#print axioms Sparse.Stage.smallRoot
#print axioms Sparse.Stage.bigRoot
#print axioms Sparse.Stage.external
