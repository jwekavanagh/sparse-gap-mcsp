import Search

namespace Sparse.Stage.Layout
open Sparse.Elim Sparse.Pack Sparse.Cut Sparse.Affine
open scoped Classical
variable {n w K : Nat} {α : Type} {t : Chain (Source n w)} {ws : List (Write (Label t))}

theorem poolBound (a : Layout t ws) (p : Packed K t) : a.pool.length ≤ size t + 1 := by
  have z := slotCount _ _ p
  suffices h : a.pool.length ≤ surplus t by omega
  unfold pool
  rw [List.length_map,← (costSum t).1]
  generalize Pack.roots t = l
  induction l with
  | nil => exact .refl
  | cons i l ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    split
    · rename_i k
      have v := (of_decide_eq_true k).1
      rw [List.length_cons]
      omega
    omega

structure Frame (t : Chain (Source n w)) (q : Law α) (H B R K : Nat)
    (raw : α → Vec n) (y : α → Fin w → Bool) (val : α → Wire t → Bool)
    (m rounds limit passes : Nat) where
  gs : List (Guard (Label t))
  ws : List (Write (Label t))
  run : Run (variableSite t) (first t) (indexed t) gs ws (4*K+1)
  a : Layout t ws
  j : Nat
  seen : List (Fin n)
  early : j < rounds
  ready : Ready q H B R raw y val j seen a
  terminal : ∀ b : Batch a H, OK q B R raw y val seen b → b.promo.keys.length ≤ m
  k : Nat
  free : Label t → Prop
  rest : List (Label t)
  hs : List (Guard (Label t))
  vs : List (Write (Label t))
  short : k < passes
  few : waiting rest hs ≤ limit
  sweep : Sweep (4*K+1) k (remain (variableSite t) (first t)) a.pool gs free rest hs vs

theorem frame (t : Chain (Source n w)) (packed : Packed K t) (q : Law α) (H B R : Nat)
    (raw : α → Vec n) (y : α → Fin w → Bool) (val : α → Wire t → Bool)
    (m rounds limit passes : Nat) (room : n < rounds*(m+1))
    (allow : size t + 1 < passes*(limit+1)) :
    Nonempty (Frame t q H B R K raw y val m rounds limit passes) := by
  obtain ⟨gs,ws,r,more⟩ := prepare t packed
  obtain ⟨j,seen,a,early,ready,terminal⟩ := stop q H B R raw y val ws m rounds room
  obtain ⟨k,free,rest,hs,vs,short,few,s⟩ :=
    more a.pool passes limit a.eligible (Nat.lt_of_le_of_lt (a.poolBound packed) allow)
  exact ⟨⟨gs,ws,r,a,j,seen,early,ready,terminal,k,free,rest,hs,vs,short,few,s⟩⟩

end Sparse.Stage.Layout
#print axioms Sparse.Stage.Layout.poolBound
#print axioms Sparse.Stage.Layout.frame
