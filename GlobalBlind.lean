import Exterior

namespace Sparse.Neighborhood
open Sparse.Affine Sparse.Name
variable {n j K D e M m L T loss : Nat} {α : Type}

theorem incident (b : Board n j K) (prof : Profile b) (ed : α → List (Fin n))
    (inc : ∀ t i, i ∈ ed t → (readers b i).length ≤ D) :
    Incidence (fees b prof) ed D := by
  intro a i hi
  unfold fees
  rw [List.filter_map,List.length_map]
  exact inc a i hi

def errorBudget (q : Law α) (pins ed : α → List (Fin n)) (M D K : Nat) :=
  (mass q*M + 2*q.M (fun t => (pins t).length) + D*q.M (fun t => (ed t).length)) *
    amplification K * K

theorem independentBound {p : Law (Vec n)} {q : Law α} {raw : α → Vec n}
    (fair : Name.Fair p) (same : mass p = mass q)
    (law : Name.Close p q raw (radius K*K) e)
    (small : e * 2^(radius K*K+1) ≤ mass q)
    (b : Board n j K) (prof : Profile b) (v : α → Vec n) (h : α → Fin j → Bool)
    (pins ed : α → List (Fin n)) (fib : ∀ t, Fiber b (v t) (h t) (pins t) M)
    (agree : ∀ t i, i ∉ ed t → v t i = raw t i)
    (inc : ∀ t i, i ∈ ed t → (readers b i).length ≤ D) :
    mass q * inner b prof + p.M (total (fees b prof)) ≤
      mass q*j + errorBudget q pins ed M D K := by
  have z := global fair same law small b v h pins ed fib agree inc
  have a := p.mono (fun x => inner b prof + total (fees b prof) x)
    (fun _ => j + K*(badList b).length) (totalCap b prof)
  rw [p.add,constM,constM,same,Nat.mul_add,Nat.mul_left_comm _ K,Nat.mul_comm K] at a
  exact Nat.le_trans a (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right K z))

theorem shorten {p : Law (Vec n)} {q : Law α} {raw : α → Vec n}
    (law : Name.Close p q raw (radius K*K) e) : Name.Close p q raw K e := by
  intro s l
  apply law
  unfold radius
  rw [Nat.succ_mul]
  omega

def fitsAt (s : Sample n) (K M L T e : Nat) :=
  Small s M ∧ (∀ t ∈ s.ts, clean K t) ∧
  (rates K s.x s.ts).reserve ≤ L ∧ lengthBudget s.ts ≤ T+e

theorem atBound (s : Sample n) (K M L T e : Nat) (h : fitsAt s K M L T e) :
    n ≤ M+s.pins.length+(T+e)+(obs K s).actual ∧
    2*(obs K s).mean ≤ 2*(obs K s).blindMean + 2^K * L := by
  obtain ⟨⟨c,b,lift⟩,ok,r,w⟩ := h
  obtain ⟨j,d⟩ := ratesBound K s.x s.ts ok
  have p := forestDimension s.ts s.x s.pins c M b lift
  unfold Affine.bounded at j
  have a := Nat.mul_le_mul_left (2^K) r
  unfold obs
  omega

theorem offset (K M L T e V : Nat) (p : Law (Sample n))
    (pos : 0 < mass p)
    (support : ∀ f g, (∀ s, fitsAt s K M L T e → f s ≤ g s) → p.M f ≤ p.M g)
    (comparison : 2^K * p.M (fun s => (obs K s).actual) ≤
        p.M (fun s => (obs K s).mean) + 2^K * (mass p * e))
    (alternatives : 2^K * p.M (fun s => s.pins.length) +
        p.M (fun s => (obs K s).blindMean) ≤ 2^K * (mass p * (T+e+V))) :
    6*n ≤ 3*L+12*T+6*M+18*e+6*V := by
  have a := support (fun _ => n)
    (fun s => M+s.pins.length+(T+e)+(obs K s).actual)
    (fun s h => (atBound s K M L T e h).1)
  have b := support (fun s => 2*(obs K s).mean)
    (fun s => 2*(obs K s).blindMean + 2^K * L)
    (fun s h => (atBound s K M L T e h).2)
  simp only [p.add,constM p] at a
  simp only [p.add,leftScale p,constM p] at b
  have c := Nat.mul_le_mul_left (2^K) a
  have z : 0 < 2^K * mass p := Nat.mul_pos (Nat.pow_pos (by decide)) pos
  apply Nat.le_of_mul_le_mul_left _ z
  simp only [Nat.mul_add,Nat.mul_assoc,
    Nat.mul_left_comm (mass p) 6,Nat.mul_left_comm (2^K) 6,
    Nat.mul_left_comm (mass p) 3,Nat.mul_left_comm (2^K) 3,
    Nat.mul_left_comm (mass p) 12,Nat.mul_left_comm (2^K) 12,
    Nat.mul_left_comm (mass p) 18,Nat.mul_left_comm (2^K) 18] at c b comparison alternatives ⊢
  omega

/-- The cap on blindness is a conclusion. The caller provides local pieces,
their visible and ordinary incidences, and the reconstruction fiber at each sample. -/
theorem readBound {p : Law (Vec n)} {q : Law α} {raw : α → Vec n}
    (fair : Name.Fair p) (same : mass p = mass q) (pos : 0 < mass q)
    (law : Name.Close p q raw (radius K*K) e)
    (small : e * 2^(radius K*K+1) ≤ mass q)
    (b : Board n j K) (prof : Profile b) (v : α → Vec n) (h : α → Fin j → Bool)
    (pins ed : α → List (Fin n)) (fib : ∀ t, Fiber b (v t) (h t) (pins t) M)
    (agree : ∀ t i, i ∉ ed t → v t i = raw t i)
    (inc : ∀ t i, i ∈ ed t → (readers b i).length ≤ D)
    (sample : α → Sample m) (net : List (Charge n K K))
    (occ : Incidence net ed D)
    (costAt : ∀ a, (obs K (sample a)).actual = total net (v a))
    (meanAt : ∀ a, (obs K (sample a)).mean = average net (v a))
    (blindAt : ∀ a, (obs K (sample a)).blindMean ≤ average (fees b prof) (v a))
    (V : Nat) (pinCount : ∀ a, (sample a).pins.length ≤ inner b prof + (pins a).length + V)
    (ok : ∀ a, fitsAt (sample a) K M L T loss)
    (netLoss : 2 * penalty q ed net D e ≤ mass q * loss)
    (space : mass q*j + errorBudget q pins ed M D K + q.M (fun t => (pins t).length) +
      penalty q ed (fees b prof) D e ≤ mass q * (T+loss)) :
    6*m ≤ 3*L+12*T+6*M+18*loss+6*V := by
  apply offset K M L T loss V (image q sample) pos
  · intro f g u
    exact q.mono _ _ (fun a => u _ (ok a))
  · change 2^K * q.M (fun a => (obs K (sample a)).actual) ≤
      q.M (fun a => (obs K (sample a)).mean) + 2^K * (mass q * loss)
    simp only [costAt,meanAt]
    apply Nat.le_trans (compared fair (shorten law) net v ed D agree occ)
    apply Nat.add_le_add (Nat.le_refl _)
    apply Nat.mul_le_mul_left
    unfold penalty at netLoss
    rw [Nat.mul_add,Nat.mul_left_comm 2 net.length,← Nat.mul_assoc 2 K e] at netLoss
    exact netLoss
  · change 2^K * q.M (fun a => (sample a).pins.length) +
      q.M (fun a => (obs K (sample a)).blindMean) ≤ 2^K * (mass q * (T+loss+V))
    have a := independentBound fair same law small b prof v h pins ed fib agree inc
    have c := q.mono (fun t => (sample t).pins.length)
      (fun t => inner b prof + (pins t).length + V) pinCount
    rw [q.add,q.add,constM,constM] at c
    have cap : q.M (fun t => (sample t).pins.length) + p.M (total (fees b prof)) +
        penalty q ed (fees b prof) D e ≤ mass q * (T+loss+V) := by
      rw [Nat.mul_add (mass q) _ V]; omega
    have t := upperEdited fair (shorten law) (fees b prof) v ed D agree (incident b prof ed inc)
    have u := Nat.le_trans (q.mono (fun a => (obs K (sample a)).blindMean)
      (fun a => average (fees b prof) (v a)) blindAt) t
    have z := Nat.mul_le_mul_left (2^K) cap
    unfold penalty at z
    simp only [Nat.mul_add] at u z ⊢
    omega

end Sparse.Neighborhood
#print axioms Sparse.Neighborhood.incident
#print axioms Sparse.Neighborhood.independentBound
#print axioms Sparse.Neighborhood.shorten
#print axioms Sparse.Neighborhood.atBound
#print axioms Sparse.Neighborhood.offset
#print axioms Sparse.Neighborhood.readBound
