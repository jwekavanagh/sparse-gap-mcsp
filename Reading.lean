import Influence

namespace Sparse.Select
open Sparse.Stage Sparse.Elim Sparse.Pack Sparse.Cut Sparse.Affine Sparse.Cascade
open scoped Classical
variable {n w K H B R rounds passes m limit : Nat} {α : Type}
    {q : Law α} {raw : α → Vec n} {y : α → Fin w → Bool}
    {t : Chain (Source n w)} {val : α → Wire t → Bool}
    (z : Layout.Frame t q H B R K raw y val m rounds limit passes)

def sample (t : Chain (Source n w)) (raw : α → Vec n) (y : α → Fin w → Bool)
    (val : α → Wire t → Bool) (x : α) := env t (raw x) (y x) (val x)

theorem plainShown (x : α) (i : Label t) (h : Stage.hidden (rate z).u i = 0) :
    plain z (Layout.vector z.a raw y val x) i = sample t raw y val x i := by
  change Sum.elim _ _ (z.a.lookup i) = _
  change Sum.elim (fun _ => 0) (fun _ => 1) (z.a.lookup i) = 0 at h
  cases e : z.a.lookup i with
  | inl j =>
    change sample t raw y val x (z.a.site j) = _
    rw [← z.a.inv e]
  | inr => simp [e] at h

theorem plainHidden (x : α) (i : Label t) (h : Stage.hidden (rate z).u i = 1) :
    plain z (Layout.vector z.a raw y val x) i = fallback i := by
  by_cases u : ∃ j, z.a.site j = i
  · obtain ⟨j,rfl⟩ := u
    simp [rate,Stage.hidden,Layout.view,Layout.hit] at h
  simp [plain,Stage.state,rate,Layout.view,Layout.lookup,u]

theorem incomeWitness (t : Chain (Source n w)) (i : Fin w) :
    income t (.inl (.inr (.inl i))) = Extract.wk t i := by
  simp only [income,Extract.wk]
  congr 1
  funext j
  rcases j with j|(j|b)
  · simp [atLabel,Extract.witness]
  · by_cases b : j = i
    · subst j; simp [atLabel,Extract.witness,onlyRaw]
    simp [atLabel,Extract.witness,b,Ne.symm b]
  simp [atLabel,Extract.witness]

theorem usedWitness (v : Write (Label t)) (hv : v ∈ z.ws) (i : Fin w)
    (h : Sum.inl (.inr (.inl i)) ∈ Cut.leaves v.item.2) : 1 ≤ Extract.wk t i := by
  obtain ⟨b,c⟩ := inputSplit z.run (.inr (.inl i)) rfl
  rw [incomeWitness] at c
  have k : 1 ≤ consumers Prod.snd (atom (.inl (.inr (.inl i)))) z.ws +
      Stage.charge (atom (.inl (.inr (.inl i)))) z.ws := by
    rw [pay _ _ _ z.run.2.2.2.1]
    apply Nat.le_trans _ (part _ v.item _ (List.mem_map_of_mem hv))
    exact Extract.used _ _ h
  omega

theorem direct (packed : Packed K t) (x : α) (v : Write (Label t))
    (hv : v ∈ z.ws) (s : safe z v) (i : Label t) (hi : i ∈ Cut.leaves v.item.2)
    (no : unknowns (rate z) i = false) (unused : ¬needed z i) :
    plain z (Layout.vector z.a raw y val x) i =
      Single.clearOnce (sample t raw y val x) (Witness.onceW t) i := by
  have low : ¬ regular t (rate z).u i := by
    intro r
    have k : unknowns (rate z) i = true := decide_eq_true (Or.inl r)
    simp [no] at k
  have p := z.a.policy z.sweep
  rcases i with (j|(j|c))|j
  · have e := Extract.firstAvoid t v.item
      (by rw [← (original z.run).1];exact List.mem_map_of_mem hv) _ hi
    have a : z.a.site j = .inl (.inl j) := by
      rcases z.a.spec j with b|b
      · exact b
      simp [first,b.1] at e
    apply plainShown
    rw [← a]
    simp [Stage.hidden,rate,Layout.view,Layout.hit]
  · have h := usedWitness z v hv j hi
    simp only [regular,incomeWitness] at low
    have e : Extract.wk t j = 1 := by omega
    rw [plainHidden z x _ (p.ext _ rfl)]
    simp [Single.clearOnce,Witness.onceW,e,fallback]
  · rw [plainHidden z x _ (p.ext _ rfl)]
    rfl
  apply plainShown
  by_cases h : Stage.hidden (rate z).u (.inr j) = 1
  · have q : degree t j ≠ 1 := by
      intro a
      exact (of_decide_eq_true s.2) j (List.mem_filter.mpr
        ⟨Extract.allRoots t j,decide_eq_true a⟩) hi
    have g := Extract.positive t packed j
    have m : ¬9 ≤ degree t j := fun b => low ⟨h,b⟩
    exact False.elim (unused ⟨p.small j h (by omega) (by omega),no⟩)
  change ¬ Sum.elim (fun _ => 0) (fun _ => 1) (z.a.lookup (.inr j)) = 1 at h
  change Sum.elim (fun _ => 0) (fun _ => 1) (z.a.lookup (.inr j)) = 0
  cases e : z.a.lookup (.inr j) <;> simp [e] at h ⊢

end Sparse.Select
#print axioms Sparse.Select.plainShown
#print axioms Sparse.Select.plainHidden
#print axioms Sparse.Select.incomeWitness
#print axioms Sparse.Select.usedWitness
#print axioms Sparse.Select.direct
