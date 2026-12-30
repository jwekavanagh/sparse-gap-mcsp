import Edits
import ReadTwice

namespace Sparse.Name
open Sparse.Affine
variable {m n K B D e M L T loss : Nat} {α : Type}

/-- A family of local charges can have arbitrarily many readers at
unchanged sites. Incidence is required only on the edit lists. -/
def Incidence (cs : List (Charge m K B)) (changes : α → List (Fin m)) (d : Nat) :=
  ∀ a, ∀ i ∈ changes a, (cs.filter fun c => affected c i).length ≤ d

def penalty (q : Law α) (changes : α → List (Fin m)) (cs : List (Charge m K B))
    (d err : Nat) := cs.length*(B*err) + B*(d*q.M (fun a => (changes a).length))

/-- A local representation of both observables suffices. Hidden values
may vary with the sample as long as the charges have these identities. -/
structure Charges (sample : α → Sample n) (actual : α → Vec m) (K B : Nat) where
  net : List (Charge m K B)
  blind : List (Charge m K B)
  costAt : ∀ a, (obs K (sample a)).actual = total net (actual a)
  meanAt : ∀ a, (obs K (sample a)).mean = average net (actual a)
  blindAt : ∀ a, (obs K (sample a)).blindMean = average blind (actual a)

theorem fromLocal {p : Law (Vec m)} {q : Law α} {raw : α → Vec m}
    (hp : Fair p) (law : Close p q raw K e) (pos : 0 < mass q)
    (sample : α → Sample n) (actual : α → Vec m) (changes : α → List (Fin m))
    (agree : ∀ a i, i ∉ changes a → actual a i = raw a i)
    (c : Charges sample actual K B)
    (netInc : Incidence c.net changes D) (blindInc : Incidence c.blind changes D)
    (ok : ∀ a, valid (sample a) K M L T loss)
    (small : 2 * penalty q changes c.net D e ≤ mass q * loss)
    (independentCap : q.M (fun a => (sample a).pins.length) + p.M (total c.blind) +
      penalty q changes c.blind D e ≤ mass q * (2*L+T+loss)) :
    6*n ≤ 27*L+12*T+6*M+18*loss := by
  apply readTwice K M L T loss (image q sample) pos
  · intro f g h
    exact q.mono _ _ (fun a => h _ (ok a))
  · change 2^K * q.M (fun a => (obs K (sample a)).actual) ≤
      q.M (fun a => (obs K (sample a)).mean) + 2^K * (mass q * loss)
    simp only [c.costAt,c.meanAt]
    apply Nat.le_trans (compared hp law c.net actual changes D agree netInc)
    apply Nat.add_le_add (Nat.le_refl _)
    apply Nat.mul_le_mul_left
    unfold penalty at small
    rw [Nat.mul_add,Nat.mul_left_comm 2 c.net.length,← Nat.mul_assoc 2 B e] at small
    exact small
  · change 2^K * q.M (fun a => (sample a).pins.length) +
      q.M (fun a => (obs K (sample a)).blindMean) ≤ 2^K * (mass q * (2*L+T+loss))
    simp only [c.blindAt]
    have b := upperEdited hp law c.blind actual changes D agree blindInc
    have k := Nat.mul_le_mul_left (2^K) independentCap
    unfold penalty at k
    simp only [Nat.mul_add] at b k ⊢
    omega

end Sparse.Name
#print axioms Sparse.Name.fromLocal
