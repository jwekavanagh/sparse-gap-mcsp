import Entry

namespace Sparse.Stage
open Sparse.Elim Sparse.Pack Sparse.Cut
variable {ι : Type} {m w K : Nat}

theorem testSize (a : Active ι) (s t : Expr ι) :
    (tests a s).length = (tests a t).length := by
  induction a generalizing s t <;> simp [tests] <;> solve | apply_assumption

theorem joinedBound (b : Bool) (x y : Piece ι) :
    (guards (join b x y)).length ≤ (guards x).length + (guards y).length + 1 := by
  cases b <;> cases x <;> cases y <;> simp [join,guards,tests] <;>
    simp only [testSize _ _ (.con true)] <;> omega

theorem guardSize (p : ι → Bool) (a : Expr ι) :
    (guards (separate p a)).length ≤ 2*area a + 1 := by
  induction a with
  | lit i => cases h : p i <;> simp [separate,guards,tests,h,area]
  | con => simp [separate,guards,area]
  | inv a ih =>
    rw [area,separate]
    generalize separate p a = y at ih ⊢
    cases y
    · exact ih
    · simp only [Cut.flip,guards,tests] at *
      rw [testSize _ _ (.con true)]
      exact ih
  | mul a b ih jh | xor a b ih jh =>
    rw [separate,area]
    apply Nat.le_trans (joinedBound _ _ _)
    omega

theorem localPacked (t : Chain ι) (h : Packed K t) (p : Label t → Bool) :
    LocalSize p (forest t) (4*K+1) := by
  intro e he
  have b := width t K h e he
  refine ⟨by omega,?_,?_⟩
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
    have u := boundDemands t K h Sum.inl Sum.inr c hc
    have v := guardSize p (equation c)
    have a : area (equation c) ≤ area c.rhs + 1 := by
      cases c with
      | mk target rhs => cases target <;> simp [equation,area]
    omega
  · have k := congrArg List.length (order p [e])
    simp [keysOf,predictions] at k
    rw [k]
    exact Nat.le_trans (List.length_filter_le _ _) (by omega)

end Sparse.Stage
#print axioms Sparse.Stage.testSize
#print axioms Sparse.Stage.joinedBound
#print axioms Sparse.Stage.guardSize
#print axioms Sparse.Stage.localPacked
