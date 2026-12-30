import PromotionCost

namespace Sparse.Name
open Sparse.Affine
variable {n K D e R d k : Nat} {α : Type}

inductive Growth (q : Law α) (K D R : Nat) (raw : α → Vec n) :
    Nat → List (Fin n) → (α → Vec n) → Prop
  | start : Growth q K D R raw 0 [] raw
  | step {k seen v} (prev : Growth q K D R raw k seen v)
      (r : Promotion n K) (z : α → Vec n) (fresh : ∀ i ∈ r.keys, i ∉ seen)
      (errors : q.M (fun a => cost r (v a) (z a)) ≤ R)
      (inc : ∀ j ∈ seen, (r.keys.filter fun i => readsAt r i j).length ≤ D) :
      Growth q K D R raw (k+1) (r.keys++seen) (fun a => overwrite r (v a) (z a))

def allowance (n D R e : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 3*R + (3*D+1)*allowance n D R e k + n*(3*e)

theorem freshSites {q : Law α} {raw v : α → Vec n} {seen : List (Fin n)}
    (g : Growth q K D R raw k seen v) :
    seen.Nodup ∧ ∀ a i, i ∉ seen → v a i = raw a i := by
  induction g with
  | start => exact ⟨List.nodup_nil,fun _ _ _ => rfl⟩
  | step _ r z fresh _ _ ih =>
    constructor
    · exact List.nodup_append.mpr ⟨r.distinct,ih.1,fun i hi j hj eq => fresh i hi (eq.symm ▸ hj)⟩
    intro a i hi
    simp only [List.mem_append,not_or] at hi
    simp [overwrite,hi.1,ih.2 a i hi.2]

theorem closeAfter {p : Law (Vec n)} {q : Law α} {raw v : α → Vec n} {seen : List (Fin n)}
    (g : Growth q K D R raw k seen v) (hp : Fair p) (hd : K+1 ≤ d)
    (law : Close p q raw (d*(K+1)^k) e) :
    ∃ (x : α → Vec n) (ed : α → List (Fin n)),
      Close p q x d e ∧ (∀ a, ed a ⊆ seen) ∧
      (∀ a i, i ∉ ed a → x a i = v a i) ∧
      q.M (fun a => (ed a).length) ≤ allowance n D R e k := by
  induction g generalizing d with
  | start =>
    refine ⟨raw,fun _ => [],by simpa using law,fun _ _ h => h,fun _ _ _ => rfl,?_⟩
    simp [constM,allowance]
  | @step k seen v prev r z fresh errors inc ih =>
    rw [Nat.pow_succ,Nat.mul_comm ((K+1)^k),← Nat.mul_assoc] at law
    have le : d ≤ d*(K+1) := by rw [Nat.mul_succ];omega
    obtain ⟨x,ed,c,sub,f,b⟩ := ih (Nat.le_trans hd le) law
    refine ⟨fun a => advance r (x a),fun a => revise r (x a) (z a) (ed a),?_,?_,
      fun a => keep r _ _ _ _ (f a),?_⟩
    · have t := transfer hp [plan r] d e (q:=q) (raw:=x) (by simpa using c)
      exact t
    · intro a i hi
      rcases List.mem_append.mp hi with h|h
      · exact List.mem_append.mpr (.inl (List.mem_filter.mp h).1)
      · exact List.mem_append.mpr (.inr (sub a h))
    have z1 := propagate (raw:=x) (q:=q) r hp
      (e:=e) (fun s h => c s (Nat.le_trans h (Nat.le_trans hd le))) v z ed f
      (fun a i h => inc i (sub a h))
    have lim : r.keys.length ≤ n := by
      have h : r.keys ⊆ List.finRange n := by intro i _;simp
      simpa using r.distinct.length_le_of_subset h
    rw [allowance]
    exact Nat.le_trans z1 (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ errors) (Nat.mul_le_mul_left _ b))
      (Nat.mul_le_mul_right _ lim))

end Sparse.Name
#print axioms Sparse.Name.freshSites
#print axioms Sparse.Name.closeAfter
