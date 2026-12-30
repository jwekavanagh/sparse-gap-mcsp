import Income

namespace Sparse.Stage
open Sparse.Elim Sparse.Cut Sparse.Pack Sparse.Cascade
variable {ι η β : Type} {n w : Nat}

def price (l : Universe ι) (tickets : ι → β → Prediction) (y : β) : Prediction :=
  ⟨sum l.elems (fun i => (tickets i y).full),sum l.elems (fun i => (tickets i y).discount),
   sum l.elems (fun i => (tickets i y).bonus)⟩

theorem perWire (l : Universe ι) (row : ι → Entry) (tickets : ι → β → Prediction)
    (ys : List β) (key : Prediction → Nat) (cap : Entry → Nat)
    (eq : ∀ y, key (price l tickets y) = sum l.elems (fun i => key (tickets i y)))
    (h : ∀ i, sum ys (fun y => key (tickets i y)) ≤ cap (row i)) :
    Cascade.sum (ys.map (price l tickets)) key ≤ Cascade.sum (l.elems.map row) cap := by
  simp only [Cascade.sum,List.map_map,Function.comp_def,eq]
  have x := swap l.elems ys (fun i y => key (tickets i y))
  rw [← show (ys.map (fun y => sum l.elems (fun i => key (tickets i y)))).sum =
      sum ys (fun y => sum l.elems (fun i => key (tickets i y))) from rfl] at x
  rw [← x]
  generalize l.elems = ls
  induction ls with
  | nil => exact Nat.le_refl _
  | cons i ls ih => exact Nat.add_le_add (h i) ih

theorem matching (t : Chain (Source n w)) {free : Label t → Prop}
    (u : View (Label t) η n free) (gs hs : List (Guard (Label t))) (vs : List (Write (Label t)))
    (req : Label t → Nat) (err : Nat) (row : Label t → Entry) (ys : List β)
    (tickets : Label t → β → Prediction)
    (initial : ∀ g ∈ gs, Valid id g) (last : ∀ g ∈ hs, Valid id g)
    (writes : ∀ z ∈ vs, Valid Prod.snd z)
    (localRows : ∀ i, Detail u gs hs vs req i (row i))
    (supply : ∀ i, (row i).supply = income t i)
    (paid : ∀ y ∈ ys, covered (price (labels t) tickets y))
    (full : ∀ i, sum ys (fun y => (tickets i y).full) ≤ (row i).full)
    (disc : ∀ i, sum ys (fun y => (tickets i y).discount) ≤ (row i).discount)
    (bonus : ∀ i, sum ys (fun y => (tickets i y).bonus) ≤ (row i).bonus)
    (count : (once t).length ≤ sum (labels t).elems (fun i => (row i).ordinary) +
      sum (labels t).elems (fun i => (row i).visible) + ys.length + err)
    (ord : (Pack.twice t).length + sum (labels t).elems (fun i => (row i).ordinary) =
      ((List.finRange n).filter u.ord).length)
    (unresolved : ∀ z ∈ vs, req z.item.1 ≤ weight (Stage.hidden u) z.item.2) :
    Matching t u gs hs vs ((labels t).elems.map row)
      (ys.map (price (labels t) tickets)) req err := by
  obtain ⟨h,a,b,c,j,k⟩ := totals (labels t) u gs hs vs req row initial last writes localRows
  refine ⟨h,List.forall_mem_map.mpr paid,perWire _ _ _ _ _ _ (fun _ => rfl) full,
    perWire _ _ _ _ _ _ (fun _ => rfl) disc,perWire _ _ _ _ _ _ (fun _ => rfl) bonus,
    ?_,?_,?_,a,b,c,j,k,unresolved⟩
  · simp only [Cascade.sum,List.map_map,Function.comp_def,supply]
    exact Nat.le_of_eq (incomeTotal t)
  · simp only [Cascade.sum,List.map_map,Function.comp_def,List.length_map]
    exact count
  · simp only [Cascade.sum,List.map_map,Function.comp_def]
    exact ord

end Sparse.Stage
#print axioms Sparse.Stage.perWire
#print axioms Sparse.Stage.matching
