import Rounds

namespace Sparse.Name
open Sparse.Affine
variable {n : Nat} {α : Type}

theorem integral {p : Law (Vec n)} {q : Law α} {raw : α → Vec n} {d e : Nat}
    (law : Close p q raw d e) (s : List (Fin n)) (size : s.length ≤ d)
    (f : Vec n → Nat) (h : Local s f) (B : Nat) (bound : ∀ x, f x ≤ B) :
    p.M f ≤ q.M (fun a => f (raw a)) + B*e ∧
    q.M (fun a => f (raw a)) ≤ p.M f + B*e := by
  induction B generalizing f with
  | zero =>
    have z : f = fun _ => 0 := funext fun x => Nat.eq_zero_of_le_zero (bound x)
    simp [z,constM]
  | succ b ih =>
    let g := fun x => f x - 1
    let k := fun x => decide (0 < f x)
    have u := ih g (fun x y a => by simp [g,h x y a]) (fun x => by
      have := bound x; unfold g; omega)
    have v := law s size k (fun x y a => by simp [k,h x y a])
    have w (x) : f x = g x + bit (k x) := by
      simp [g,k,bit]; split <;> omega
    have a : p.M f = p.M g + p.M (fun x => bit (k x)) := by
      exact (congrArg p.M (funext w)).trans (p.add _ _)
    have c : q.M (fun a => f (raw a)) =
        q.M (fun a => g (raw a)) + q.M (fun a => bit (k (raw a))) :=
      (congrArg q.M (funext fun a => w (raw a))).trans (q.add _ _)
    rw [a,c,Nat.succ_mul]
    omega

theorem varyLocal (s t : List (Fin n)) (f : Vec n → Nat) (h : Local s f) :
    Local s (fun x => vary t x f) := by
  induction t with
  | nil => exact h
  | cons i t ih =>
    intro x y eq
    have a (b : Bool) : vary t (set i x b) f = vary t (set i y b) f := by
      apply ih
      intro j hj
      simp [set,eq j hj]
    have z := congr (congrArg Nat.add (a false)) (a true)
    exact z

theorem varyBound (t : List (Fin n)) (f : Vec n → Nat) (B : Nat)
    (bound : ∀ x, f x ≤ B) (x : Vec n) : vary t x f ≤ 2^t.length*B := by
  induction t generalizing x with
  | nil => simpa [vary] using bound x
  | cons i t ih =>
    simp only [List.length_cons,Nat.pow_succ,vary,Nat.mul_right_comm _ 2 B]
    exact Nat.le_trans (Nat.add_le_add (ih _) (ih _)) (by omega)

theorem resampleClose {p : Law (Vec n)} {q : Law α} {raw : α → Vec n} {d e : Nat}
    (hp : Fair p) (law : Close p q raw d e) (s t : List (Fin n)) (size : s.length ≤ d)
    (f : Vec n → Nat) (h : Local s f) (B : Nat) (bound : ∀ x, f x ≤ B) :
    2^t.length * q.M (fun a => f (raw a)) ≤
      q.M (fun a => vary t (raw a) f) + 2^t.length * (2*B*e) := by
  have u := (integral law s size f h B bound).2
  have v := (integral law s size _ (varyLocal s t f h) _ (varyBound t f B bound)).1
  rw [resample p hp,Nat.mul_comm (p.M f),Nat.mul_assoc _ B e] at v
  have w := Nat.mul_le_mul_left (2^t.length) u
  rw [Nat.mul_add] at w
  rw [Nat.mul_assoc 2 B e,Nat.mul_left_comm _ 2]
  omega

structure Charge (n K B : Nat) where
  sites : List (Fin n)
  resampled : List (Fin n)
  cost : Vec n → Nat
  size : sites.length ≤ K
  count : resampled.length ≤ K
  locality : Local sites cost
  bounded : ∀ x, cost x ≤ B

variable {K B : Nat}

def avg (c : Charge n K B) (x : Vec n) :=
  2^(K-c.resampled.length) * vary c.resampled x c.cost

theorem scaled {p : Law (Vec n)} {q : Law α} {raw : α → Vec n} {e : Nat}
    (hp : Fair p) (law : Close p q raw K e) (c : Charge n K B) :
    2^K*q.M (fun a => c.cost (raw a)) ≤ q.M (fun a => avg c (raw a)) +
      2^K*(2*B*e) := by
  have k := resampleClose hp law c.sites c.resampled c.size c.cost c.locality B c.bounded
  have z := Nat.mul_le_mul_left (2^(K-c.resampled.length)) k
  rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc _ (2^c.resampled.length),
      ← Nat.pow_add,Nat.sub_add_cancel c.count] at z
  unfold avg
  rw [leftScale]
  exact z

def total (cs : List (Charge n K B)) (x : Vec n) := (cs.map fun c => c.cost x).sum
def average (cs : List (Charge n K B)) (x : Vec n) := (cs.map fun c => avg c x).sum

theorem summed {p : Law (Vec n)} {q : Law α} {raw : α → Vec n} {e : Nat}
    (hp : Fair p) (law : Close p q raw K e) (cs : List (Charge n K B)) :
    2^K*q.M (fun a => total cs (raw a)) ≤ q.M (fun a => average cs (raw a)) +
      2^K*(cs.length*(2*B*e)) := by
  unfold total average
  induction cs with
  | nil => simp [constM]
  | cons c cs ih =>
    have b := scaled hp law c
    simp only [List.map_cons,List.sum_cons,q.add,List.length_cons,Nat.succ_mul cs.length,Nat.mul_add]
    omega

end Sparse.Name
#print axioms Sparse.Name.integral
#print axioms Sparse.Name.varyLocal
#print axioms Sparse.Name.varyBound
#print axioms Sparse.Name.resampleClose
#print axioms Sparse.Name.scaled
#print axioms Sparse.Name.summed
