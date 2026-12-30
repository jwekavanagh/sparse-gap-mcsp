import Refund

namespace Sparse.Stage
open Sparse.Cut Sparse.Pack Sparse.Elim
open scoped Classical
variable {ι : Type} {d k : Nat}

noncomputable def atom (i j : ι) := if j = i then 1 else 0

noncomputable def singles (pool : List ι) (gs : List (Guard ι)) (i : ι) :=
  decide (i ∈ pool ∧ bill (atom i) (gs.map Mark.item) = 1)

noncomputable def waiting (pool : List ι) (gs : List (Guard ι)) : Nat :=
  (pool.filter (singles pool gs)).length

theorem distinctSingles (pool : List ι) (gs : List (Guard ι)) :
    ((predictions (singles pool gs) (gs.map Mark.item)).map Prod.fst).Nodup := by
  apply noRepeat
  intro i
  refine ⟨atom i,by simp [atom],?_⟩
  rw [(accounting _ _ _).1]
  cases h : singles pool gs i with
  | true =>
    have b := (of_decide_eq_true h : i ∈ pool ∧ bill (atom i) (gs.map Mark.item) = 1).2
    have w : (fun j => if singles pool gs j then atom i j else 0) = atom i := by
      funext j
      by_cases e : j = i
      · subst j;simp [h]
      · simp [atom,e]
    rw [w,b];exact Nat.le_refl _
  | false =>
    have w : (fun j => if singles pool gs j then atom i j else 0) = fun _ => 0 := by
      funext j
      by_cases e : j = i
      · subst j;simp [h]
      · simp [atom,e]
    rw [w]
    simp only [bill,show weight (fun _ : ι => 0) = fun _ => 0 from funext zeroWeight,nilCost];omega

/-- A stage selects *all* surviving candidates of occurrence count one,
from the same syntax at every sample. -/
inductive Sweep (d : Nat) : Nat → (ι → Prop) → List ι → List (Guard ι) →
    (ι → Prop) → List ι → List (Guard ι) → List (Write ι) → Prop
  | stop (can pool gs) : Sweep d 0 can pool gs can pool gs []
  | step {can pool gs next ws n free rest hs vs}
      (run : Run can (singles pool gs) gs next ws d)
      (tail : Sweep d n (remain can (singles pool gs)) (remove (singles pool gs) pool)
        next free rest hs vs) :
      Sweep d (n+1) can pool gs free rest hs (ws++vs)

theorem chooseSweep (b t : Nat) (can : ι → Prop) (pool : List ι) (gs : List (Guard ι))
    (legal : ∀ i ∈ pool, can i) (valid : ∀ g ∈ gs, Valid id g)
    (size : ∀ e ∈ gs.map Mark.item, area e ≤ k)
    (room : pool.length < b*(t+1)) :
    ∃ n free rest hs vs, n < b ∧ waiting rest hs ≤ t ∧
      Sweep (2*k+1) n can pool gs free rest hs vs := by
  induction b generalizing can pool gs with
  | zero => simp at room
  | succ b ih =>
    by_cases small : waiting pool gs ≤ t
    · exact ⟨0,can,pool,gs,[],Nat.succ_pos _,small,.stop _ _ _⟩
    let p := singles pool gs
    have policy : ∀ i, p i = true → can i := by
      intro i hi
      have h : i ∈ pool ∧ bill (atom i) (gs.map Mark.item) = 1 := of_decide_eq_true hi
      exact legal i h.1
    obtain ⟨next,ws,r⟩ := advance p gs valid policy (distinctSingles pool gs) (localArea p _ k size)
    have dec : (remove p pool).length < b*(t+1) := by
      have a : waiting pool gs + (remove p pool).length = pool.length := Sparse.partition pool p
      rw [Nat.succ_mul] at room
      omega
    have cap : ∀ e ∈ next.map Mark.item, area e ≤ k := by
      rw [r.1]
      exact reducedArea _ _ _ size
    have elig : ∀ i ∈ remove p pool, remain can p i := by
      intro i hi
      obtain ⟨a,h⟩ := List.mem_filter.mp hi
      exact ⟨legal i a,by simpa using h⟩
    obtain ⟨n,free,rest,hs,vs,nb,u,y⟩ := ih _ _ _ elig r.2.2.1 cap dec
    exact ⟨n+1,free,rest,hs,ws++vs,Nat.succ_lt_succ nb,u,.step r y⟩

end Sparse.Stage
#print axioms Sparse.Stage.distinctSingles
#print axioms Sparse.Stage.chooseSweep
