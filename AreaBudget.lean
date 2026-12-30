import FirstStage

namespace Sparse.Stage
open Sparse.Cut Sparse.Pack Sparse.Elim
variable {ι : Type}

def branches : Active ι → Nat
  | .single => 0
  | .inv a => branches a
  | .phase a s | .pass a s => branches a + area s + 1
  | .meet a b | .parity a b => branches a + branches b + 1

def budget : Piece ι → Nat
  | .plain t => area t
  | .priv a _ => branches a

theorem sizeJoin (b : Bool) (x y : Piece ι) :
    budget (join b x y) = budget x + budget y + 1 := by
  cases b <;> cases x <;> cases y <;> simp [join,budget,branches,area,Nat.add_comm]

theorem sizeSeparate (p : ι → Bool) (e : Expr ι) :
    budget (separate p e) = area e := by
  induction e with
  | lit i => cases h : p i <;> simp [separate,budget,area,branches,h]
  | con => rfl
  | inv a ih =>
    rw [separate,area,← ih]
    cases separate p a <;> rfl
  | mul a b ih jh | xor a b ih jh => rw [separate,sizeJoin,ih,jh,area]

theorem testsBound (a : Active ι) (s : Expr ι) :
    ((tests a s).map area).sum ≤ branches a + area s := by
  induction a generalizing s with
  | single => simp [tests]
  | inv a ih => exact ih (.inv s)
  | phase a b ih =>
    have h := ih (.xor s b)
    rw [area] at h
    rw [tests,branches]
    omega
  | pass a b ih =>
    have h := ih s
    rw [tests,branches,List.map_cons,List.sum_cons]
    omega
  | parity a b ih jh =>
    have k := ih (.con false)
    have l := jh s
    simp only [area] at k
    simp only [tests,branches,List.map_append,List.sum_append]
    omega
  | meet a b ih jh =>
    have k := ih (.con true)
    have l := jh (.con true)
    simp only [area] at k l
    simp only [tests,branches,List.map_cons,List.sum_cons,List.map_append,List.sum_append]
    omega

theorem reducedArea (p : ι → Bool) (es : List (Expr ι)) (d : Nat)
    (b : ∀ e ∈ es, area e ≤ d) : ∀ e ∈ reduced p es, area e ≤ d := by
  intro e he
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp he
  have k := b a ha
  rw [← sizeSeparate p a] at k
  generalize separate p a = y at h k
  cases y with
  | plain t =>
    simp [guards] at h
    exact h.symm ▸ k
  | priv t v =>
    have u := testsBound t (.con true)
    simp only [area,Nat.add_zero] at u
    exact Nat.le_trans (part _ _ area h) (Nat.le_trans u k)

theorem localArea (p : ι → Bool) (es : List (Expr ι)) (d : Nat)
    (b : ∀ e ∈ es, area e ≤ d) : LocalSize p es (2*d+1) := by
  intro e he
  have h := b e he
  have l : (leaves e).length ≤ 2*d+1 := by
    rw [countLeaves]
    have := areaLeaves e
    omega
  refine ⟨l,?_,?_⟩
  · have := guardSize p e
    omega
  · have k := congrArg List.length (order p [e])
    simp [keysOf,predictions] at k
    rw [k]
    exact Nat.le_trans (List.length_filter_le _ _) l

end Sparse.Stage
#print axioms Sparse.Stage.sizeJoin
#print axioms Sparse.Stage.sizeSeparate
#print axioms Sparse.Stage.testsBound
#print axioms Sparse.Stage.reducedArea
#print axioms Sparse.Stage.localArea
