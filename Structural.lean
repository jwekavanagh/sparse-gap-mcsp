import Envelope

namespace Sparse.Surplus
open Sparse.Pack Sparse.Elim Sparse.Inner Sparse.Lower Sparse.Savings

/-- One error N/(40D) for both terms, on the same chain. -/
def Joint (N G Q B W D : Nat) : Prop :=
  max (83*(D*N) + 37*(D*Q)) (40*(D*(2*N+Q+B))) ≤ 40*(D*G)+N ∧ W ≤ 3*B

def Ceiling (N G D : Nat) : Prop := 40*(D*G) ≤ 83*(D*N)+N

/-- Upper bounds with slack N/D for Q and N/(40D) for B and W. -/
def ReadBounds (N Q B W D : Nat) : Prop :=
  D*Q ≤ N ∧ 40*(D*B) ≤ 3*(D*N)+N ∧ 40*(D*W) ≤ 9*(D*N)+N

theorem combineBounds {N G Q B W C D : Nat} (cap : G ≤ C*N)
    (a : (83*D-1)*N + 37*D*Q ≤ 40*D*G)
    (b : (2*N+Q+B)*((C+2)*(40*D)) ≤ G*((C+2)*(40*D)+1)+2*N)
    (w : W ≤ 3*B) : Joint N G Q B W D := by
  refine ⟨Nat.max_le.mpr ⟨?_,?_⟩,w⟩
  · rw [Nat.sub_mul,Nat.one_mul,Nat.mul_assoc 83,Nat.mul_assoc 37,Nat.mul_assoc 40] at a
    omega
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < C+2 by omega)
    rw [Nat.mul_add G, Nat.mul_one, Nat.mul_comm (2*N+Q+B), Nat.mul_comm G ((C+2)*(40*D)),
        Nat.mul_assoc (C+2), Nat.mul_assoc (C+2), Nat.mul_assoc 40, Nat.mul_assoc 40] at b
    rw [Nat.mul_add (C+2), Nat.add_mul C 2 N]
    omega

/-- A ceiling at precision 6D implies all three read bounds at precision D. -/
theorem readArithmetic {N G Q B W D : Nat} (h : Joint N G Q B W (6*D))
    (u : Ceiling N G (6*D)) : ReadBounds N Q B W D := by
  obtain ⟨m,w⟩ := h
  obtain ⟨a,b⟩ := Nat.max_le.mp m
  have c := Nat.mul_le_mul_left D w
  rw [Nat.mul_left_comm D 3] at c
  unfold Ceiling at u
  rw [Nat.mul_assoc 6, Nat.mul_assoc 6] at u
  rw [Nat.mul_assoc 6, Nat.mul_assoc 6, Nat.mul_assoc 6] at a
  rw [Nat.mul_assoc 6, Nat.mul_assoc 6, Nat.mul_add D, Nat.mul_add D,
      Nat.mul_left_comm D 2] at b
  unfold ReadBounds
  omega

theorem jointBound (L s : Nat → Nat) (low : Near L) (high : SparseCut s)
    (C D : Nat) (p : 0 < D) :
    Eventually (fun n => ∀ {w : Nat} {a : Index (2^n) n} (t : Chain (Source (2^n) w)),
      Clean t → Small t → Gap a (L n) (s n) (eval t) → size t ≤ C*2^n →
      Joint (2^n) (size t) (excess t) (credit t) (load t onlyWitness) D) := by
  obtain ⟨i,u⟩ := allSizes L s low high D p
  obtain ⟨j,v⟩ := Sparse.Stability.stability L s low high ((C+2)*(40*D))
    (Nat.mul_pos (by omega) (by omega))
  refine ⟨i+j,?_⟩
  intro n hn w a t cl sm gap cap
  exact combineBounds cap (u n (by omega) t cl sm gap)
    (v n (by omega) t cl sm gap) (third t)

theorem nearReads (L s : Nat → Nat) (low : Near L) (high : SparseCut s)
    (D : Nat) (p : 0 < D) :
    Eventually (fun n => ∀ {w : Nat} {a : Index (2^n) n} (t : Chain (Source (2^n) w)),
      Clean t → Small t → Gap a (L n) (s n) (eval t) → Ceiling (2^n) (size t) (6*D) →
      ReadBounds (2^n) (excess t) (credit t) (load t onlyWitness) D) := by
  obtain ⟨i,u⟩ := jointBound L s low high 3 (6*D) (by omega)
  refine ⟨i,?_⟩
  intro n hn w a t cl sm gap cap
  have bound : size t ≤ 3*2^n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 6*D by omega)
    have e := Nat.mul_le_mul_right (2^n) (show 1 ≤ 6*D by omega)
    rw [Nat.one_mul] at e
    rw [Nat.mul_left_comm (6*D) 3]
    unfold Ceiling at cap
    omega
  exact readArithmetic (u n hn t cl sm gap bound) cap

/-- Select the chain for each verifier before fixing any precision. -/
theorem normalizeFamily {w g : Nat → Nat}
    {f : ∀ n, (Source (2^n) (w n) → Bool) → Bool}
    (c : ∀ n, Circuit _ (g n) (f n)) :
    ∃ t : ∀ n, Chain (Source (2^n) (w n)),
      ∀ n, eval (t n) = f n ∧ Clean (t n) ∧ Small (t n) ∧ size (t n) ≤ g n := by
  exact ⟨fun n => Classical.choose (normalize (c n)),
         fun n => Classical.choose_spec (normalize (c n))⟩

/-- Fix any normalized family once. Precision may subsequently vary. -/
theorem family (L s : Nat → Nat) (low : Near L) (high : SparseCut s)
    {w : Nat → Nat} {a : ∀ n, Index (2^n) n}
    (t : ∀ n, Chain (Source (2^n) (w n)))
    (valid : Eventually (fun n => Clean (t n) ∧ Small (t n) ∧
      Gap (a n) (L n) (s n) (eval (t n)))) :
    ((∃ C : Nat, Eventually (fun n => size (t n) ≤ C*2^n)) →
      ∀ D : Nat, 0 < D → Eventually (fun n =>
        Joint (2^n) (size (t n)) (excess (t n)) (credit (t n)) (load (t n) onlyWitness) D)) ∧
    ((∀ E : Nat, 0 < E → Eventually (fun n => Ceiling (2^n) (size (t n)) E)) →
      ∀ D : Nat, 0 < D → Eventually (fun n =>
        ReadBounds (2^n) (excess (t n)) (credit (t n)) (load (t n) onlyWitness) D)) := by
  obtain ⟨i,u⟩ := valid
  constructor
  · rintro ⟨C,j,v⟩ D p
    obtain ⟨k,h⟩ := jointBound L s low high C D p
    refine ⟨i+j+k,?_⟩
    intro n hn
    obtain ⟨cl,sm,g⟩ := u n (by omega)
    exact h n (by omega) (t n) cl sm g (v n (by omega))
  · intro upper D p
    obtain ⟨j,v⟩ := upper (6*D) (by omega)
    obtain ⟨k,h⟩ := nearReads L s low high D p
    refine ⟨i+j+k,?_⟩
    intro n hn
    obtain ⟨cl,sm,g⟩ := u n (by omega)
    exact h n (by omega) (t n) cl sm g (v n (by omega))

end Sparse.Surplus
#print axioms Sparse.Surplus.combineBounds
#print axioms Sparse.Surplus.readArithmetic
#print axioms Sparse.Surplus.jointBound
#print axioms Sparse.Surplus.nearReads
#print axioms Sparse.Surplus.normalizeFamily
#print axioms Sparse.Surplus.family
