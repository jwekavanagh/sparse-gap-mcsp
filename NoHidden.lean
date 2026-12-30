import Expressions

namespace Sparse.Split
open Sparse.Elim Sparse.Affine Sparse.Neighborhood
open scoped Classical
variable {n K D e : Nat} {η α : Type}

abbrev Test (n : Nat) (η : Type) := Expr (Fin n ⊕ η)

noncomputable def retain (t : Test n η) := decide (∃ x z, ev (Sum.elim x z) t = false)

noncomputable def active (es : Tests n η) := es.filter retain

def misses (es : Tests n η) (x : Vec n) (z : η → Bool) :=
  (es.filter fun t => !(ev (Sum.elim x z) t)).length

def spike (i : Fin n) (t : Test n η) :=
  weight (Sum.elim (fun k => if k = i then 1 else 0) (fun _ => 0)) t

def replace : Fin n ⊕ η → Expr (Fin n)
  | .inl i => .lit i
  | .inr _ => .con false

theorem scope (t : Test n η) (u : holes t = 0) (x y : Vec n) (z w : η → Bool)
    (agree : ∀ i ∈ Cut.leaves (Pack.sub replace t), x i = y i) :
    ev (Sum.elim x z) t = ev (Sum.elim y w) t := by
  have eq (a : Vec n) (b : η → Bool) :
      ev (Sum.elim a b) t = ev a (Pack.sub replace t) := by
    rw [Pack.subEv]
    apply Pack.weightAgree t _ _ _ u
    rintro (i|v) h
    · rfl
    · contradiction
  rw [eq x z,eq y w]
  exact Cut.frozen _ _ _ agree

theorem spanSize (t : Test n η) : (Cut.leaves (Pack.sub replace t)).length =
    weight (Sum.elim (fun _ => 1) (fun _ => 0)) t := by
  rw [Cut.countLeaves,Pack.subWeight]
  apply congrArg (fun f => weight f t)
  funext i;cases i <;> rfl

theorem leafSum (t : Expr α) (w : α → Nat) :
    ((Cut.leaves t).map w).sum = weight w t := by
  induction t <;> simp_all [Cut.leaves,weight,List.sum_append]

theorem editsCost (t : Test n η) (x y : Vec n) (z : η → Bool)
    (ed : List (Fin n)) (agree : ∀ i, i ∉ ed → x i = y i) :
    bit (!ev (Sum.elim y z) t) ≤ bit (!ev (Sum.elim x z) t) +
      (ed.map fun i => spike i t).sum := by
  by_cases h : (ed.map fun i => spike i t).sum = 0
  · have vary : ∀ i ∈ ed, spike i t = 0 := by
      intro i hi
      have := member ed i hi (fun j => spike j t)
      omega
    have eq : ev (Sum.elim y z) t = ev (Sum.elim x z) t := by
      apply Cut.frozen
      rintro (i|v) hi
      · apply Eq.symm;apply agree i;intro he
        have z0 := vary i he
        unfold spike at z0
        rw [← leafSum] at z0
        have k := member _ _ hi (Sum.elim (fun k => if k = i then 1 else 0) (fun _ => 0))
        rw [z0] at k
        simp at k
      rfl
    rw [eq,h,Nat.add_zero];exact Nat.le_refl _
  unfold bit;split <;> omega

theorem edited (es : Tests n η) (x y : Vec n) (z : η → Bool)
    (ed : List (Fin n)) (agree : ∀ i, i ∉ ed → x i = y i)
    (inc : ∀ i ∈ ed, occurrences es i ≤ D) :
    misses es y z ≤ misses es x z + ed.length * D := by
  have a := monotone es _ _ (fun t => editsCost t x y z ed agree)
  rw [Neighborhood.plus,transpose es ed (fun t i => spike i t),countTrue,countTrue] at a
  exact Nat.le_trans a (Nat.add_le_add (Nat.le_refl _)
    (Switch.sumBound _ _ D (fun i hi => inc i hi)))

theorem lower {p : Law (Vec n)} {q : Law α} {raw : α → Vec n}
    (fair : Name.Fair p) (same : mass p = mass q) (law : Name.Close p q raw K e)
    (small : e * 2^(K+1) ≤ mass q) (es : Tests n η) (width : short es K)
    (z : α → η → Bool) :
    mass q*T (active es) ≤ q.M (fun a => misses es (raw a) (z a)) * 2^(K+1) := by
  unfold active T misses
  rw [Switch.expectation q es (fun t a => !ev (Sum.elim (raw a) (z a)) t)]
  induction es with
  | nil => simp
  | cons t es ih =>
    rw [short,List.forall_mem_cons] at width
    have k := ih width.2
    rw [List.map_cons,List.sum_cons,Nat.add_mul,List.filter_cons]
    split
    · next h =>
      rw [List.filter_cons]
      split
      · next u =>
        obtain ⟨x,w,b⟩ := of_decide_eq_true h
        have c := sampled fair same law small _ (Nat.le_trans (Nat.le_of_eq (spanSize t)) width.1) x
        rw [List.length_cons,Nat.mul_succ,Nat.add_comm _ (mass q)]
        refine Nat.add_le_add (Nat.le_trans c (Nat.mul_le_mul_right _ (q.mono _ _ ?_))) k
        intro a
        cases r : agrees (Cut.leaves (Pack.sub replace t)) x (raw a) with
        | false => exact Nat.zero_le _
        | true =>
          have g := scope t (of_decide_eq_true u) (raw a) x (z a) w ((criterion _ _ _).mp r)
          rw [g,b];exact Nat.le_refl _
      · omega
    · omega

end Sparse.Split
#print axioms Sparse.Split.scope
#print axioms Sparse.Split.spanSize
#print axioms Sparse.Split.leafSum
#print axioms Sparse.Split.editsCost
#print axioms Sparse.Split.edited
#print axioms Sparse.Split.lower
