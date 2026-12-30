import SupplyFormula

namespace Sparse.Select
open Sparse.Stage Sparse.Elim Sparse.Pack Sparse.Cut
variable {ι : Type} {k d K : Nat} {gs hs : List (Guard ι)}
  {can free : ι → Prop} {pool rest : List ι} {vs : List (Write ι)}

theorem writeSize {p : ι → Bool} (r : Run can p gs hs vs d)
    (h : ∀ e ∈ gs.map Mark.item, area e ≤ 2*K) :
    ∀ v ∈ vs, (leaves v.item.2).length ≤ 2*K+1 := by
  intro v hv
  have b : v.item ∈ predictions p (gs.map Mark.item) := by
    rw [← r.2.1]; exact List.mem_map_of_mem hv
  obtain ⟨e,he,m⟩ := List.mem_flatMap.mp b
  have q : v.item ∈ predictions p [e] := by simp [predictions,m]
  have a := part _ v.item (fun z : ι × Expr ι => weight (fun _ => 1) z.2) q
  have y := (accounting p [e] (fun _ => 1)).2
  have f := weightMono e (u:=fun i => if p i then 0 else 1) (v:=fun _ => 1)
    (by intro i;split <;> omega)
  have := h _ he
  have := areaLeaves e
  rw [countLeaves]
  simp only [bill,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero] at y
  omega

theorem writesSize (s : Sweep d k can pool gs free rest hs vs)
    (h : ∀ e ∈ gs.map Mark.item, area e ≤ 2*K) :
    ∀ v ∈ vs, (leaves v.item.2).length ≤ 2*K+1 := by
  induction s with
  | stop => simp
  | step r _ ih =>
    exact List.forall_mem_append.mpr ⟨writeSize r h,ih (testStep r h).2⟩

end Sparse.Select
#print axioms Sparse.Select.writeSize
#print axioms Sparse.Select.writesSize
