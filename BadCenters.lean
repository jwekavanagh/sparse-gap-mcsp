import PackingSwitch

namespace Sparse.Neighborhood
open Sparse.Affine Sparse.Switch
variable {n j K D e M : Nat} {α : Type}

def agrees (s : List (Fin n)) (a x : Vec n) := s.all fun i => decide (x i = a i)

theorem criterion (s : List (Fin n)) (a x : Vec n) :
    agrees s a x = true ↔ ∀ i ∈ s, x i = a i := by simp [agrees]

theorem localized (s : List (Fin n)) (a : Vec n) : Local s (agrees s a) := by
  intro x y h
  apply Bool.eq_iff_iff.mpr
  rw [criterion,criterion]
  exact ⟨fun v i hi => (h i hi).symm.trans (v i hi),fun v i hi => (h i hi).trans (v i hi)⟩

theorem realize (s : List (Fin n)) (a x : Vec n) (f : Vec n → Nat)
    (h : ∀ i, i ∉ s → x i = a i) :
    f a ≤ vary s x f := by
  induction s generalizing x with
  | nil => rw [show x = a from funext (fun i => h i (by simp))];exact Nat.le_refl _
  | cons i s ih =>
    have r := ih (fun j => if j=i then a i else x j) (by
      intro j hj
      by_cases e : j = i
      · simp [e]
      simp [e,h j (by simp [e,hj])])
    rw [vary]
    cases u : a i <;> rw [u] at r <;> omega

theorem floorMass {p : Law (Vec n)} (fair : Name.Fair p)
    (s : List (Fin n)) (a : Vec n) :
    mass p ≤ p.M (fun x => bit (agrees s a x)) * 2^s.length := by
  rw [← Name.resample p fair]
  apply p.mono
  intro x
  let y := fun i => if i ∈ s then a i else x i
  have eq : agrees s a y = true := (criterion _ _ _).mpr (fun i hi => by simp [y,hi])
  exact Nat.le_trans (Nat.le_of_eq (show 1 = bit (agrees s a y) by rw [eq];rfl))
    (realize s y x (fun v => bit (agrees s a v)) (fun i hi => by simp [y,hi]))

theorem sampled {p : Law (Vec n)} {q : Law α} {raw : α → Vec n}
    (fair : Name.Fair p) (same : mass p = mass q) (law : Name.Close p q raw D e)
    (small : e * 2^(D+1) ≤ mass q) (s : List (Fin n)) (size : s.length ≤ D) (a : Vec n) :
    mass q ≤ q.M (fun t => bit (agrees s a (raw t))) * 2^(D+1) := by
  have h := floorMass fair s a
  rw [same] at h
  have c := (law s size _ (localized s a)).1
  have u := Nat.le_trans h (Nat.mul_le_mul c (Nat.pow_le_pow_right (by decide) size))
  rw [Nat.add_mul] at u
  rw [Nat.pow_succ,← Nat.mul_assoc] at small ⊢
  omega

open scoped Classical

noncomputable def badList (b : Board n j K) :=
  (List.finRange j).filter (fun c => decide (Bad b c))

noncomputable def word (b : Board n j K) (c : Fin j) : Vec n :=
  if h : Bad b c then Classical.choose (trigger b c h) else fun _ => false

theorem validWord (b : Board n j K) (c : Fin j) (hc : c ∈ badList b) :
    fires b c (word b c) := by
  have h := of_decide_eq_true (List.mem_filter.mp hc).2
  simp only [word,dite_eq_left h]
  exact Classical.choose_spec (trigger b c h)

noncomputable def hit (b : Board n j K) (c : Fin j) := agrees (patch b c) (word b c)

def amplification (K : Nat) := 2^(radius K*K+1) * (radius K * radius K)

theorem global {p : Law (Vec n)} {q : Law α} {raw : α → Vec n}
    (fair : Name.Fair p) (same : mass p = mass q)
    (law : Name.Close p q raw (radius K*K) e)
    (small : e * 2^(radius K*K+1) ≤ mass q)
    (b : Board n j K) (v : α → Vec n) (h : α → Fin j → Bool)
    (pins ed : α → List (Fin n)) (fib : ∀ t, Fiber b (v t) (h t) (pins t) M)
    (agree : ∀ t i, i ∉ ed t → v t i = raw t i)
    (inc : ∀ t i, i ∈ ed t → (readers b i).length ≤ D) :
    mass q * (badList b).length ≤
      (mass q*M + 2*q.M (fun t => (pins t).length) + D*q.M (fun t => (ed t).length)) *
        amplification K := by
  obtain ⟨ys,sub,pair,d⟩ := independent (badList b) (meet b) (radius K*radius K)
    (reflexive b) (fun c _ => degree b _ ((List.nodup_finRange _).filter _) c)
  let z := fun c t => hit b c (raw t)
  have up : q.M (fun t => (ys.filter fun c => z c t).length) ≤
      mass q*M + 2*q.M (fun t => (pins t).length) + D*q.M (fun t => (ed t).length) := by
    rw [← constM,← leftScale,← leftScale,← q.add,← q.add]
    apply q.mono
    intro t
    exact afterEdits b _ _ _ _ _ _ _ (fib t) (agree t) (inc t) _
      (pair.filter _) (word b) (fun c hc => validWord b c (sub (List.mem_filter.mp hc).1))
      (fun c hc => (criterion _ _ _).mp (List.mem_filter.mp hc).2)
  rw [expectation q ys z] at up
  have low (l : List (Fin j)) : mass q*l.length ≤
      (l.map fun c => q.M (fun t => bit (z c t))).sum * 2^(radius K*K+1) := by
    induction l with
    | nil => simp
    | cons c l ih =>
      rw [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons,Nat.add_mul,Nat.add_comm _ (mass q)]
      exact Nat.add_le_add (sampled fair same law small _ (patchSize b c) (word b c)) ih
  refine Nat.le_trans (Nat.mul_le_mul_left _ d) ?_
  unfold amplification
  rw [← Nat.mul_assoc,← Nat.mul_assoc _ (2^(radius K*K+1))]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (low ys) (Nat.mul_le_mul_right _ up))

end Sparse.Neighborhood
#print axioms Sparse.Neighborhood.criterion
#print axioms Sparse.Neighborhood.localized
#print axioms Sparse.Neighborhood.realize
#print axioms Sparse.Neighborhood.floorMass
#print axioms Sparse.Neighborhood.sampled
#print axioms Sparse.Neighborhood.validWord
#print axioms Sparse.Neighborhood.global
