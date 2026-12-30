import ByWire
import Absent

namespace Sparse.Stage
open Sparse.Elim Sparse.Cut
variable {ι : Type} {d k : Nat} {gs hs : List (Guard ι)} {vs : List (Write ι)}
    {can free : ι → Prop} {pool rest : List ι}

theorem appendConsumers (f : ι → Nat) (ws vs : List (Write ι))
    (a : ∀ z ∈ ws, Valid Prod.snd z) (b : ∀ z ∈ vs, Valid Prod.snd z) :
    consumers Prod.snd f (ws++vs) = consumers Prod.snd f ws + consumers Prod.snd f vs := by
  have u := pay _ f _ a
  have v := pay _ f _ b
  have y := pay Prod.snd f (ws++vs) (List.forall_mem_append.mpr ⟨a,b⟩)
  simp only [charge,targets,List.filterMap_append,List.map_append,List.sum_append] at y u v
  omega

theorem runAt {p : ι → Bool} (r : Run can p gs hs vs d) (i : ι) :
    charge (atom i) hs + charge (atom i) vs = (if p i then 0 else charge (atom i) gs) ∧
    consumers id (atom i) hs + consumers Prod.snd (atom i) vs =
      (if p i then 0 else consumers id (atom i) gs) := by
  obtain ⟨a,b⟩ := r.2.2.2.2.2.1 (atom i)
  cases e : p i with
  | false =>
    have h : (fun j => if p j then 0 else atom i j) = atom i := by
      funext j
      by_cases g : j = i
      · subst j; simp [e]
      · simp [atom,g]
    rw [h] at a b
    exact ⟨a,b⟩
  | true =>
    have h : (fun j => if p j then 0 else atom i j) = fun _ => 0 := by
      funext j
      by_cases g : j = i
      · subst j; simp [e]
      · simp [atom,g]
    rw [h] at a b
    rw [a,b]
    simp only [consumers,charge,Pack.zeroWeight,nilCost]
    simp

theorem occurrence (s : Sweep d k can pool gs free rest hs vs)
    (valid : ∀ g ∈ gs, Valid id g) (i : ι) :
    ∃ p q : Nat,
      consumers id (atom i) gs = consumers Prod.snd (atom i) vs + p + consumers id (atom i) hs ∧
      charge (atom i) gs = charge (atom i) vs + q + charge (atom i) hs ∧
      ((p+q = 0 ∧ (i ∈ pool → i ∈ rest)) ∨
       (p+q = 1 ∧ i ∈ pool ∧ i ∉ rest ∧ countAt hs i = 0)) := by
  classical
  induction s with
  | stop => exact ⟨0,0,by simp [consumers,charge,targets],by simp [charge,targets],.inl ⟨rfl,id⟩⟩
  | @step can pool gs next ws n free rest hs vs r tail ih =>
    obtain ⟨p,q,x,y,f⟩ := ih r.2.2.1
    obtain ⟨a,b⟩ := runAt r i
    have z := appendConsumers (atom i) ws vs r.2.2.2.1 (sweepShape tail r.2.2.1).2.1
    have t : charge (atom i) (ws++vs) = charge (atom i) ws + charge (atom i) vs := by
      simp only [charge,targets,List.filterMap_append,List.map_append,List.sum_append]
    cases e : singles pool gs i with
    | false =>
      simp [e] at a b
      refine ⟨p,q,by omega,by omega,?_⟩
      rcases f with u|u
      · exact .inl ⟨u.1,fun hi => u.2 (List.mem_filter.mpr ⟨hi,by simp [e]⟩)⟩
      exact .inr ⟨u.1,(List.mem_filter.mp u.2.1).1,u.2.2⟩
    | true =>
      simp [e] at a b
      have elig : i ∈ pool ∧ countAt gs i = 1 := of_decide_eq_true e
      have no : i ∉ remove (singles pool gs) pool := by simp [remove,e]
      have bound : consumers id (atom i) gs + charge (atom i) gs = countAt gs i :=
        pay _ _ _ valid
      have last : consumers id (atom i) hs + charge (atom i) hs = countAt hs i :=
        pay _ _ _ (sweepShape tail r.2.2.1).1
      have absent : i ∉ rest := by
        clear x y f
        have sub {c g f z l r m o} (u : Sweep (ι:=ι) d c g l r f z m o) : z ⊆ l := by
          induction u with
          | stop => exact fun _ h => h
          | step _ _ hi => exact fun _ h => (List.mem_filter.mp (hi h)).1
        exact fun h => no (sub tail h)
      refine ⟨consumers id (atom i) gs,charge (atom i) gs,by omega,by omega,
        .inr ⟨by omega,elig.1,absent,by omega⟩⟩

end Sparse.Stage
#print axioms Sparse.Stage.appendConsumers
#print axioms Sparse.Stage.runAt
#print axioms Sparse.Stage.occurrence
