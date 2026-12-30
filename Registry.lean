import Numbering

namespace Sparse.Split
open Sparse.Fold Sparse.Assembly Sparse.Elim Sparse.Affine
variable {n j K : Nat} {η α : Type}

theorem indexed (l : List α) : (List.finRange l.length).map l.get = l := by
  apply List.ext_getElem
  · simp
  intro i hi h
  simp

def occurrences (es : Tests n η) (i : Fin n) :=
  (es.map fun e => weight (Sum.elim (fun k => if k = i then 1 else 0) (fun _ => 0)) e).sum

def short (es : Tests n η) (K : Nat) :=
  ∀ e ∈ es, weight (Sum.elim (fun _ => 1) (fun _ => 0)) e ≤ K

theorem unit (i : Fin n) (l : List (Fin n)) :
    (l.map (fun k => if k = i then 1 else 0)).sum = l.count i := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    by_cases e : k = i <;> simp [e,ih,Nat.add_comm]

theorem conservation (es : Tests n η) (i : Fin n) :
    ((register es).map fun u => (args u.expr).count i).sum = occurrences es i := by
  unfold register occurrences
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
    have z := uses (fun k => if k = i then 1 else 0) e
    unfold count at z
    simp only [unit] at z
    rw [z]

theorem member (xs : List α) (a : α) (ha : a ∈ xs) (f : α → Nat) :
    f a ≤ (xs.map f).sum := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem ha
  rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons];omega

theorem narrow (es : Tests n η) (small : short es K)
    (u : Node n η) (hu : u ∈ register es) : (args u.expr).length ≤ K := by
  obtain ⟨e,he,h⟩ := List.mem_flatMap.mp hu
  have z := uses (fun _ => 1) e
  have a := member (listing (split e)) u h (fun a => ((args a.expr).map fun _ => 1).sum)
  have k : ∀ l : List (Fin n), (l.map fun _ => 1).sum = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_comm]
  rw [k] at a
  exact Nat.le_trans a (Nat.le_trans (Nat.le_of_eq z) (small e he))

def catalog (es : Tests n η) (ord : Fin n → Bool) (small : short es K)
    (two : ∀ i, ord i = true → occurrences es i ≤ 2) :
    Pieces n (register es).length K where
  s c := ((register es).get c).expr
  ord := ord
  size c := narrow es small _ (List.get_mem _ _)
  limit i h := by
    have z := conservation es i
    rw [← indexed (register es),List.map_map] at z
    exact Nat.le_trans (Nat.le_of_eq z) (two i h)

theorem visits (es : Tests n η) (ord : Fin n → Bool) (small : short es K)
    (two : ∀ i, ord i = true → occurrences es i ≤ 2) (i : Fin n) :
    (Neighborhood.readers (board (catalog es ord small two)) i).length ≤ occurrences es i := by
  have z := conservation es i
  rw [← indexed (register es),List.map_map] at z
  exact Nat.le_trans (incidenceCount (catalog es ord small two).s i _).1 (Nat.le_of_eq z)

end Sparse.Split
#print axioms Sparse.Split.indexed
#print axioms Sparse.Split.unit
#print axioms Sparse.Split.conservation
#print axioms Sparse.Split.member
#print axioms Sparse.Split.narrow
#print axioms Sparse.Split.visits
