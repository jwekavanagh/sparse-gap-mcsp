import Span

namespace Sparse.Select
open Sparse.Stage Sparse.Elim Sparse.Pack Sparse.Cut Sparse.Affine Sparse.Cascade
open scoped Classical
variable {n w K H B R rounds passes m limit : Nat} {α : Type}
    {q : Law α} {raw : α → Vec n} {y : α → Fin w → Bool}
    {t : Chain (Source n w)} {val : α → Wire t → Bool}
    (z : Layout.Frame t q H B R K raw y val m rounds limit passes)

theorem keyed {ι β : Type} (s : Universe ι) (l : List β)
    (key : β → Option ι) (cost : β → Nat) :
    Stage.sum s.elems (fun i => Stage.sum l (fun v => if key v = some i then cost v else 0)) ≤
      Stage.sum l cost := by
  rw [Stage.swap]
  apply sumMono
  intro v
  cases e : key v with
  | none => simp [Stage.sum,nilCost]
  | some i =>
    apply Nat.le_of_eq
    apply Extract.dotSum _ s.distinct i (s.all i) (fun _ => cost v)
    · simp
    intro j ne
    simp [Ne.symm ne]

theorem sponsor (fee : Label t → Nat) (saved : Write (Label t) → Nat)
    (final : Guard (Label t) → Nat)
    (aux : ∀ i, needed z i → ∀ v ∈ z.vs, v.item.1 = i → v.item.2 = formula z i → fee i ≤ saved v)
    (test : ∀ i, needed z i → ∀ g ∈ z.hs, g.target = some i →
      ∀ e, Peel i g.item e → formula z i = .inv e → fee i ≤ final g) :
    Stage.sum (labels t).elems (fun i => if needed z i then fee i else 0) ≤
      Stage.sum z.vs saved + Stage.sum z.hs final := by
  apply Nat.le_trans _ (Nat.add_le_add (keyed (labels t) z.vs (fun v => some v.item.1) saved)
    (keyed (labels t) z.hs Mark.target final))
  rw [← Stage.add]
  apply sumMono
  intro i
  split
  · rename_i h
    rcases (supplied z i h).1 with ⟨v,b,c,k⟩|⟨g,b,c,e,u,l⟩
    · apply Nat.le_trans _ (Nat.le_add_right _ _)
      refine Nat.le_trans ?_ (part z.vs v _ b)
      simpa [c] using aux i h v b c k
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    refine Nat.le_trans ?_ (part z.hs g _ b)
    simpa [c] using test i h g b c e u l
  exact Nat.zero_le _

theorem widthFormula (packed : Packed K t) (i : Label t) :
    (Cut.leaves (formula z i)).length ≤ 2*K+1 := by
  have init : ∀ e ∈ z.gs.map Mark.item, area e ≤ 2*K :=
    (testStep z.run (by rw [(indexValid t).1];exact packedArea t packed)).2
  by_cases h : needed z i
  · rcases (supplied z i h).1 with ⟨v,hv,_,b⟩|⟨g,hg,_,e,a,b⟩
    · rw [← b]; exact writesSize z.sweep init _ hv
    have f := (testSteps z.sweep init).2 g.item (List.mem_map_of_mem hg)
    have := areaLeaves g.item
    have c := peelCost a (fun _ => 1)
    rw [b,countLeaves,weight]
    omega
  simp [formula,h,Cut.leaves]

theorem volumeFormula (u : Label t → Nat) :
    Stage.sum (labels t).elems (fun i => if needed z i then weight u (formula z i) else 0) ≤
      bill u (z.gs.map Mark.item) := by
  apply Nat.le_trans (sponsor z _ (fun v => weight u v.item.2) (fun g => weight u g.item)
    (by intro i _ v _ _ e; rw [e]; exact .refl)
    (by intro i _ g _ _ e a b;rw [b,weight,peelCost a];omega))
  have h : bill u (z.hs.map Mark.item) + ((z.vs.map Mark.item).map (fun a => weight u a.2)).sum ≤
      bill u (z.gs.map Mark.item) := by
    suffices f : ∀ {k can pool gs free rest hs vs},
        Sweep (4*K+1) k can pool gs free rest hs vs →
        bill u (hs.map Mark.item) + ((vs.map Mark.item).map (fun a => weight u a.2)).sum ≤
          bill u (gs.map Mark.item) from f z.sweep
    intro k can pool gs free rest hs vs s
    induction s with
    | stop => simp
    | @step can pool gs next ws k free rest hs vs r _ ih =>
      have k := (accounting (singles pool gs) (gs.map Mark.item) u).2
      rw [← r.1,← r.2.1] at k
      have b : bill (fun i => if singles pool gs i then 0 else u i) (gs.map Mark.item) ≤
          bill u (gs.map Mark.item) :=
        sumMono _ _ _ (fun e => weightMono e (by intro i;split <;> omega))
      simp only [List.map_append,List.sum_append]
      omega
  rw [Nat.add_comm]
  simpa only [Stage.sum,Cut.bill,List.map_map,Function.comp_def] using h

end Sparse.Select
#print axioms Sparse.Select.keyed
#print axioms Sparse.Select.sponsor
#print axioms Sparse.Select.widthFormula
#print axioms Sparse.Select.volumeFormula
