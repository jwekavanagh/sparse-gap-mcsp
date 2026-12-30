import SweepBound
import Loose

namespace Sparse.Stage
open Sparse.Cut Sparse.Pack Sparse.Elim
open scoped Classical
variable {ι : Type} {M P E d k : Nat} {gs hs : List (Guard ι)} {vs : List (Write ι)}
    {can free : ι → Prop} {pool rest : List ι}

noncomputable def countAt (rs : List (Guard ι)) (i : ι) := bill (atom i) (rs.map Mark.item)

theorem fewAbsent {x : ι → Bool} (h : Ensemble can gs x M P E)
    (nd : pool.Nodup) (eligible : ∀ i ∈ pool, can i) :
    (pool.filter (fun i => decide (countAt gs i = 0))).length ≤ M+P := by
  obtain ⟨ps,l,b,c,ts,sub,_,fib⟩ := h
  let s := pool.filter (fun i => decide (countAt gs i = 0))
  have v : s.Nodup := nd.filter _
  let p := fun i => decide (i ∈ ps)
  have a : (s.filter p).length ≤ ps.length :=
    List.Nodup.length_le_of_subset (v.filter p) (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
  have j : (s.filter fun i => !(p i)).length ≤ M := by
    apply Sparse.Extract.unused fib c _ (v.filter _)
    · intro i hi
      obtain ⟨z,g⟩ := List.mem_filter.mp hi
      exact ⟨eligible _ (List.mem_filter.mp z).1,by simpa [p] using g⟩
    · intro i hi
      have eq : countAt gs i = 0 :=
        of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hi).1).2
      have w := Sparse.Split.costSub (weight (atom i)) _ _ sub
      exact Nat.eq_zero_of_le_zero (Nat.le_trans w (Nat.le_of_eq eq))
  have q := Sparse.partition s p
  change s.length ≤ _
  omega

theorem poolInvariant (s : Sweep d k can pool gs free rest hs vs) (nd : pool.Nodup)
    (eligible : ∀ i ∈ pool, can i) :
    rest.Nodup ∧ (∀ i ∈ rest, free i) ∧ rest ⊆ pool := by
  induction s with
  | stop => exact ⟨nd,eligible,fun _ h => h⟩
  | @step can pool gs next ws n free rest hs vs r tail ih =>
    have g : ∀ i ∈ remove (singles pool gs) pool, remain can (singles pool gs) i := by
      intro i h
      obtain ⟨u,v⟩ := List.mem_filter.mp h
      exact ⟨eligible i u,by simpa using v⟩
    obtain ⟨u,v,w⟩ := ih (nd.filter _) g
    exact ⟨u,v,fun i h => (List.mem_filter.mp (w h)).1⟩

theorem exceptions {x : ι → Bool} (s : Sweep d k can pool gs free rest hs vs)
    (nd : pool.Nodup) (eligible : ∀ i ∈ pool, can i) (h : Ensemble free hs x M P E) :
    (rest.filter (fun i => decide (countAt hs i ≤ 1))).length ≤ M+P+waiting rest hs := by
  obtain ⟨u,v,_⟩ := poolInvariant s nd eligible
  have z := fewAbsent h u v
  let tiny := fun i => decide (countAt hs i ≤ 1)
  let zero := fun i => decide (countAt hs i = 0)
  have a := Sparse.partition (rest.filter tiny) zero
  have b : ((rest.filter tiny).filter zero).length ≤ M+P :=
    Nat.le_trans (List.Nodup.length_le_of_subset ((u.filter tiny).filter zero)
      (fun i hi => List.mem_filter.mpr ⟨(List.mem_filter.mp (List.mem_filter.mp hi).1).1,
        (List.mem_filter.mp hi).2⟩)) z
  have c : ((rest.filter tiny).filter fun i => !(zero i)).length ≤ waiting rest hs := by
    apply List.Nodup.length_le_of_subset ((u.filter tiny).filter _)
    intro i hi
    simp [tiny,zero] at hi
    have eq : countAt hs i = 1 := by omega
    exact List.mem_filter.mpr ⟨hi.1,decide_eq_true ⟨hi.1,eq⟩⟩
  exact Nat.le_trans (Nat.le_of_eq a.symm) (Nat.add_le_add b c)

end Sparse.Stage
#print axioms Sparse.Stage.fewAbsent
#print axioms Sparse.Stage.poolInvariant
#print axioms Sparse.Stage.exceptions
