import AreaBudget

namespace Sparse.Stage
open Sparse.Cut Sparse.Pack Sparse.Elim
variable {ι : Type} {m w K : Nat}

def remain (can : ι → Prop) (p : ι → Bool) (i : ι) := can i ∧ p i = false

def Run (can : ι → Prop) (p : ι → Bool) (rs gs : List (Guard ι)) (ws : List (Write ι))
    (d : Nat) :=
  gs.map Mark.item = reduced p (rs.map Mark.item) ∧
  ws.map Mark.item = predictions p (rs.map Mark.item) ∧
  (∀ g ∈ gs, Valid id g) ∧ (∀ w ∈ ws, Valid Prod.snd w) ∧
  (targets gs ++ targets ws).Perm (remove p (targets rs)) ∧
  (∀ w : ι → Nat,
    charge w gs + charge w ws = charge (fun i => if p i then 0 else w i) rs ∧
    consumers id w gs + consumers Prod.snd w ws =
      consumers id (fun i => if p i then 0 else w i) rs) ∧
  Chunks p rs ws ∧ ∀ x M P E, Ensemble can rs x M P E →
    Ensemble (remain can p) gs x M (P+(P+M)*d) ((E+P+M)*d) ∧
    ((ws.map Mark.item).filter (wrong x)).length ≤ (E+P+M)*d

theorem packedArea (t : Chain ι) (h : Packed K t) : ∀ e ∈ forest t, area e ≤ 2*K := by
  intro e he
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
  have u := boundDemands t K h Sum.inl Sum.inr c hc
  have a : area (equation c) ≤ area c.rhs + 1 := by
    cases c with
    | mk target rhs => cases target <;> simp [equation,area]
  omega

theorem twice (t : Chain (Source m w)) (h : Packed K t) :
    ∃ gs ws, Run (variableSite t) (first t) (indexed t) gs ws (4*K+1) ∧
      ∀ p : Label t → Bool, (∀ i, p i = true → remain (variableSite t) (first t) i) →
        (keysOf p (gs.map Mark.item)).Nodup →
        ∃ hs vs, Run (remain (variableSite t) (first t)) p gs hs vs (4*K+1) ∧
          ∀ e ∈ hs.map Mark.item, (leaves e).length ≤ 2*K+1 := by
  obtain ⟨eq,v⟩ := indexValid t
  have po : ∀ i, first t i = true → variableSite t i := by
    rintro ((i|j)|k) <;> simp [first,variableSite]
  have nd : ((predictions (first t) ((indexed t).map Mark.item)).map Prod.fst).Nodup := by
    rw [eq]
    exact distinct t
  have size := localPacked t h (first t)
  rw [← eq] at size
  obtain ⟨gs,ws,b⟩ := advance _ _ v po nd size
  refine ⟨gs,ws,b,?_⟩
  intro p pol keys
  have lim : ∀ e ∈ gs.map Mark.item, area e ≤ 2*K := by
    rw [b.1,eq]
    exact reducedArea _ _ _ (packedArea t h)
  rw [← order] at keys
  have z := localArea p _ _ lim
  rw [show 2*(2*K)+1 = 4*K+1 by omega] at z
  obtain ⟨hs,vs,y⟩ := advance _ _ b.2.2.1 pol keys z
  refine ⟨hs,vs,y,?_⟩
  rw [y.1]
  intro e he
  rw [countLeaves]
  have := reducedArea p _ _ lim e he
  have := areaLeaves e
  omega

end Sparse.Stage
#print axioms Sparse.Stage.packedArea
#print axioms Sparse.Stage.twice
