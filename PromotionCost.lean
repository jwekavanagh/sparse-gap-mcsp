import Promotion

namespace Sparse.Name
open Sparse.Affine
variable {n K D e : Nat} {α : Type}

def readsAt (r : Promotion n K) (i j : Fin n) := decide (j ∈ i :: r.sites i)

def affects (r : Promotion n K) (ed keys : List (Fin n)) :=
  (keys.map fun i => (ed.filter (readsAt r i)).length).sum

theorem impact (r : Promotion n K) (ed keys : List (Fin n))
    (h : ∀ j ∈ ed, (keys.filter fun i => readsAt r i j).length ≤ D) :
    affects r ed keys ≤ D*ed.length := by
  induction ed with
  | nil =>
    unfold affects
    induction keys with
    | nil => exact Nat.le_refl _
    | cons i s ih =>
      simp only [List.map_cons,List.sum_cons,List.filter_nil,List.length_nil,Nat.zero_add]
      exact ih (by simp)
  | cons j ed ih =>
    rw [List.forall_mem_cons] at h
    have step (xs : List (Fin n)) : affects r (j::ed) xs =
        (xs.filter fun i => readsAt r i j).length + affects r ed xs := by
      unfold affects
      induction xs with
      | nil => rfl
      | cons i xs ih =>
        simp only [List.filter_cons] at ih
        cases w : readsAt r i j <;>
          simp only [List.filter_cons,w,↓reduceIte,Bool.false_eq_true,List.map_cons,
            List.sum_cons,List.length_cons] <;> omega
    rw [step,List.length_cons,Nat.mul_succ]
    specialize ih h.2
    omega

theorem editedCost (r : Promotion n K) (x v z : Vec n) (ed : List (Fin n))
    (agree : ∀ i, i ∉ ed → x i = v i) :
    cost r x z ≤ cost r v z + affects r ed r.keys := by
  have localCost (i : Fin n) (hi : i ∈ r.keys) :
      bit (x i ^^ r.mask i x (z i)) ≤ bit (v i ^^ r.mask i v (z i)) +
        (ed.filter (readsAt r i)).length := by
    by_cases h : (ed.filter (readsAt r i)).length = 0
    · have eq (j : Fin n) (hj : j ∈ i::r.sites i) : x j = v j := by
        apply agree
        intro a
        have b := List.length_pos_of_mem (List.mem_filter.mpr
          (show j ∈ ed ∧ readsAt r i j = true from ⟨a,decide_eq_true hj⟩))
        omega
      rw [eq i List.mem_cons_self,r.reads i hi x v (fun j hj => eq _ (List.mem_cons_of_mem _ hj)),h];omega
    · cases x i ^^ r.mask i x (z i) <;> simp only [bit,Bool.false_eq_true,↓reduceIte] <;> omega
  unfold cost affects
  generalize ht : r.keys = keys
  have sub : keys ⊆ r.keys := by rw [ht];exact fun _ h => h
  clear ht
  induction keys with
  | nil => exact Nat.le_refl _
  | cons i s ih =>
    specialize ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    have a := localCost i (sub List.mem_cons_self)
    simp only [List.map_cons,List.sum_cons];omega

def revise (r : Promotion n K) (x z : Vec n) (ed : List (Fin n)) :=
  differences r x z ++ ed

theorem propagate {p : Law (Vec n)} {q : Law α} {raw : α → Vec n}
    (r : Promotion n K) (hp : Fair p) (law : Close p q raw (K+1) e)
    (v z : α → Vec n) (ed : α → List (Fin n))
    (agree : ∀ a i, i ∉ ed a → raw a i = v a i)
    (inc : ∀ a j, j ∈ ed a → (r.keys.filter fun i => readsAt r i j).length ≤ D) :
    q.M (fun a => (revise r (raw a) (z a) (ed a)).length) ≤
      3*q.M (fun a => cost r (v a) (z a)) + (3*D+1)*q.M (fun a => (ed a).length) +
        r.keys.length*(3*e) := by
  have b := batchCost r hp law z
  have c := q.mono (fun a => cost r (raw a) (z a))
    (fun a => cost r (v a) (z a)+D*(ed a).length)
    (fun a => Nat.le_trans (editedCost r _ _ _ _ (agree a))
      (Nat.add_le_add_left (impact r _ _ (inc a)) _))
  rw [q.add,leftScale] at c
  simp only [revise,List.length_append,q.add]
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 3 D]
  omega

end Sparse.Name
#print axioms Sparse.Name.impact
#print axioms Sparse.Name.editedCost
#print axioms Sparse.Name.propagate
