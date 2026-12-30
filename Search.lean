import Extend

namespace Sparse.Stage.Layout
open Sparse.Elim Sparse.Pack Sparse.Cut Sparse.Affine
variable {n w H B R j : Nat} {α : Type} {t : Chain (Source n w)} {ws : List (Write (Label t))}
    {q : Law α} {raw : α → Vec n} {y : α → Fin w → Bool} {val : α → Wire t → Bool}
    {seen : List (Fin n)} {a : Layout t ws}

def vector (a : Layout t ws) (raw : α → Vec n) (y : α → Fin w → Bool)
    (val : α → Wire t → Bool) (x : α) (i : Fin n) :=
  env t (raw x) (y x) (val x) (a.site i)

structure Ready (q : Law α) (H B R : Nat) (raw : α → Vec n) (y : α → Fin w → Bool)
    (val : α → Wire t → Bool) (j : Nat) (seen : List (Fin n)) (a : Layout t ws) : Prop where
  growth : Name.Growth q H B R raw j seen (vector a raw y val)
  used : accurate a seen

theorem initial (q : Law α) (H B R : Nat) (raw : α → Vec n) (y : α → Fin w → Bool)
    (val : α → Wire t → Bool) (ws : List (Write (Label t))) :
    Ready q H B R raw y val 0 [] (start t ws) :=
  ⟨.start,by intro i; simp [start]⟩

def OK (q : Law α) (B R : Nat) (raw : α → Vec n) (y : α → Fin w → Bool)
    (val : α → Wire t → Bool) (seen : List (Fin n)) (b : Batch a H) :=
  q.M (fun x => Name.cost b.promo (vector a raw y val x)
    (fun i => env t (raw x) (y x) (val x) (b.next i))) ≤ R ∧
  ∀ l ∈ seen, (b.promo.keys.filter fun i => Name.readsAt b.promo i l).length ≤ B

theorem step (r : Ready q H B R raw y val j seen a)
    (b : Batch a H) (good : OK q B R raw y val seen b) :
    Ready q H B R raw y val (j+1) (b.promo.keys++seen) (extend b) := by
  have h : ∀ i ∈ b.promo.keys, i ∉ seen :=
    fun i hi h => (r.used i).mp h (b.target i hi).1
  have z := Name.Growth.step r.growth b.promo
    (fun x i => env t (raw x) (y x) (val x) (b.next i)) h good.1 good.2
  have e : (fun x => Name.overwrite b.promo (vector a raw y val x)
      (fun i => env t (raw x) (y x) (val x) (b.next i))) = vector (extend b) raw y val :=
    funext fun x => overwrite b (env t (raw x) (y x) (val x))
  rw [e] at z
  exact ⟨z,updated b r.used⟩

/-- Every valid extension of more than m names consumes more than m
distinct raw sites. A maximal such sequence is short. -/
theorem stop (q : Law α) (H B R : Nat) (raw : α → Vec n) (y : α → Fin w → Bool)
    (val : α → Wire t → Bool) (ws : List (Write (Label t))) (m k : Nat)
    (room : n < k*(m+1)) :
    ∃ j seen, ∃ a : Layout t ws, j < k ∧ Ready q H B R raw y val j seen a ∧
      ∀ b : Batch a H, OK q B R raw y val seen b → b.promo.keys.length ≤ m := by
  suffices h : ∀ l i (seen : List (Fin n)) (a : Layout t ws), i+l = k → i*(m+1) ≤ seen.length →
      Ready q H B R raw y val i seen a →
      ∃ j seen, ∃ a : Layout t ws, j < k ∧ Ready q H B R raw y val j seen a ∧
        ∀ b : Batch a H, OK q B R raw y val seen b → b.promo.keys.length ≤ m from
    h k 0 [] (start t ws) (by omega) (by simp) (initial q H B R raw y val ws)
  intro l
  induction l with
  | zero =>
    intro i seen a eq bound r
    have sub : seen ⊆ List.finRange n := fun j _ => List.mem_finRange j
    have f := (Name.freshSites r.growth).1.length_le_of_subset sub
    simp only [List.length_finRange] at f
    rw [Nat.add_zero] at eq
    subst i
    omega
  | succ l ih =>
    intro i seen a eq bound r
    by_cases v : ∃ b : Batch a H, OK q B R raw y val seen b ∧ m < b.promo.keys.length
    · obtain ⟨b,good,c⟩ := v
      apply ih _ _ _ _ _ (step r b good)
      · omega
      rw [Nat.succ_mul,List.length_append]
      omega
    exact ⟨i,seen,a,by omega,r,fun b h => Nat.le_of_not_gt (fun k => v ⟨b,h,k⟩)⟩

end Sparse.Stage.Layout
#print axioms Sparse.Stage.Layout.initial
#print axioms Sparse.Stage.Layout.step
#print axioms Sparse.Stage.Layout.stop
