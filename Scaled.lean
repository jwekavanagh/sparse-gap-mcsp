import Choices

namespace Sparse.Scale
open Sparse.Stage Sparse.Select Sparse.Neighborhood Sparse.Affine Sparse.Pack Sparse.Cut
variable {N K M e w : Nat} {α : Type} {p : Law (Vec N)} {q : Law α} {raw : α → Vec N}
    {t : Chain (Source N w)}

theorem finish {X G C P δ : Nat} (c : C ≤ 3*δ) (r : M ≤ δ) (h : P ≤ δ)
    (b : K*δ ≤ 2*N)
    (fin : 83*N + 37*X ≤ 40*G + 101*(16*δ) + (52*C + 66*(M+P+4*δ))) :
    (83*N+37*X)*K ≤ 40*G*K + 4336*N := by
  have upper : 83*N+37*X ≤ 40*G + 2168*δ := by omega
  have v := Nat.mul_le_mul_right K upper
  rw [Nat.add_mul (40*G),Nat.mul_assoc 2168,Nat.mul_comm δ K] at v
  rw [Nat.mul_assoc 40] at v ⊢
  omega

theorem normalized (d : Fin N) (packed : Packed K t) (k : 0 < K) (large : K ≤ N)
    (ceiling : size t ≤ 3*N)
    (fair : Name.Fair p) (same : mass p = mass q) (pos : 0 < mass q)
    (law : Name.Close p q raw (order K) e) (tiny : scale K * e ≤ mass q)
    (yes : ∀ i, Accept (eval t) (raw i))
    (l : List (Fin N → Bool)) (cat : ∀ x, Accept (eval t) x → x ∈ l) (sm : l.length ≤ 2^M)
    (x : Fin N → Bool) (accept : Accept (eval t) x) (little : scale K*M ≤ N) :
    (83*N+37*excess t)*K ≤ 40*size t*K + 4336*N := by
  let δ := N/K+1
  have cut := cutCount K t packed
  obtain ⟨room,allow,vol,c,u,b⟩ := parameters k large ceiling cut
  have g : N ≤ K*δ := Nat.le_of_lt (by
    unfold δ; rw [Nat.mul_succ];have := Nat.mod_add_div N K; have := Nat.mod_lt N k;omega)
  have base : 2*K*factor K (resolution K) ≤ scale K := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have unit := budget k g (Nat.le_trans (Nat.mul_le_mul_right _ base) little)
    (Nat.le_trans (Nat.mul_le_mul_right _ base) tiny)
  obtain ⟨r,h,j,f⟩ := absorb pos vol c unit
  have a : 4*e ≤ mass q := Nat.le_trans (Nat.mul_le_mul_right e
    (show 4 ≤ scale K from Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))) tiny
  have v : e*2^(radius (resolution K)*resolution K+1) ≤ mass q := by
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right e (Nat.le_add_left _ _)) tiny
  have sol (i) := (acceptance t (raw i)).mp (yes i)
  let y := fun i => Classical.choose (sol i)
  let val := fun i => Classical.choose (Classical.choose_spec (sol i))
  have ev (i) : Solves t (feed (raw i) (y i)) (val i) :=
    Classical.choose_spec (Classical.choose_spec (sol i))
  have fin := Cascade.finite (W:=resolution K) (H:=support K) (loss:=δ)
    (m:=δ) (err:=16*δ) (limit:=4*δ) (rounds:=K) (passes:=K) (B:=81)
    (R:=mass q*missBound K M K) d packed (Nat.le_refl _) fair same pos (Nat.le_refl _)
    (Nat.le_refl _) (Nat.le_refl _) (wide k) law v ev l cat sm x accept room allow j
    (by unfold δ;omega) a f
  exact finish c r h b fin

end Sparse.Scale
#print axioms Sparse.Scale.finish
#print axioms Sparse.Scale.normalized
