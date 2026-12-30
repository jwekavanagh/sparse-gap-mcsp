import Stopping

namespace Sparse.Stage
open Sparse.Pack Sparse.Cut Sparse.Elim Sparse.Neighborhood
variable {ι η : Type} {n w K d k : Nat}

theorem demandsBound (t : Chain ι) (p : Packed K t) (src : ι → η) (tag : Wire t → η) :
    (demands t src tag).length ≤ surplus t + cuts t + 1 := by
  induction t with
  | out => simp [demands,surplus,cuts]
  | letE a t ih =>
    have h := ih p.2.2.2 (push src (tag none)) (fun j => tag (some j))
    have f := p.2.1
    rw [demands,List.length_cons,surplus,cuts]
    split <;> omega

theorem testStep {can : ι → Prop} {p : ι → Bool} {rs gs : List (Guard ι)}
    {ws : List (Write ι)} (r : Run can p rs gs ws d)
    (h : ∀ e ∈ rs.map Mark.item, area e ≤ 2*K) :
    gs.length ≤ rs.length*(4*K+1) ∧ (∀ e ∈ gs.map Mark.item, area e ≤ 2*K) := by
  have a : (reduced p (rs.map Mark.item)).length ≤ (rs.map Mark.item).length*(4*K+1) := by
    apply flat
    intro e he
    have := guardSize p e
    have := h e he
    omega
  rw [← r.1,List.length_map,List.length_map] at a
  exact ⟨a,by rw [r.1]; exact reducedArea _ _ _ h⟩

theorem testSteps {can free : ι → Prop} {pool rest : List ι} {gs hs : List (Guard ι)}
    {vs : List (Write ι)} (s : Sweep d k can pool gs free rest hs vs)
    (h : ∀ e ∈ gs.map Mark.item, area e ≤ 2*K) :
    hs.length ≤ gs.length*(4*K+1)^k ∧ (∀ e ∈ hs.map Mark.item, area e ≤ 2*K) := by
  induction s with
  | stop => exact ⟨by simp,h⟩
  | step r _ ih =>
    obtain ⟨a,b⟩ := testStep r h
    obtain ⟨c,z⟩ := ih b
    refine ⟨Nat.le_trans c ?_,z⟩
    rw [Nat.pow_succ',← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ a

theorem volume {t : Chain (Source n w)} (p : Packed K t) {free : Label t → Prop}
    {pool rest : List (Label t)} {gs hs : List (Guard (Label t))} {ws vs : List (Write (Label t))}
    (r : Run (variableSite t) (first t) (indexed t) gs ws d)
    (s : Sweep d k (remain (variableSite t) (first t)) pool gs free rest hs vs)
    (u : View (Label t) η n free) :
    2*bill (hidden u) (hs.map Mark.item)+hs.length ≤
      ((size t+cuts t+2)*(4*K+1)^(k+1))*(2*(2*K+1)+1) := by
  have a : (indexed t).length ≤ size t+cuts t+2 := by
    rw [indexed,List.length_map,system]
    have := demandsBound t p Sum.inl (Sum.inr (α:=Source n w))
    have := slotCount _ _ p
    omega
  obtain ⟨b,h⟩ := testStep (K:=K) r (by rw [(indexValid t).1]; exact packedArea t p)
  obtain ⟨c,g⟩ := testSteps s h
  have f : hs.length ≤ (size t+cuts t+2)*(4*K+1)^(k+1) := by
    rw [Nat.pow_succ',← Nat.mul_assoc]
    exact Nat.le_trans c (Nat.mul_le_mul_right _ (Nat.le_trans b (Nat.mul_le_mul_right _ a)))
  have y : bill (hidden u) (hs.map Mark.item) ≤ hs.length*(2*K+1) := by
    clear a b c f s
    induction hs with
    | nil => simp [bill]
    | cons z zs ih =>
      rw [List.map_cons,List.forall_mem_cons] at g
      have l := weightMono z.item (u:=hidden u) (v:=fun _ => 1) (by
        intro i; unfold hidden; cases u.label i <;> simp)
      have := areaLeaves z.item
      have := g.1
      specialize ih g.2
      rw [List.length_cons,Nat.succ_mul,List.map_cons]
      change weight (hidden u) z.item + bill (hidden u) (zs.map Mark.item) ≤ _
      omega
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ f)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm hs.length 2]
  omega

end Sparse.Stage
#print axioms Sparse.Stage.demandsBound
#print axioms Sparse.Stage.testStep
#print axioms Sparse.Stage.testSteps
#print axioms Sparse.Stage.volume
