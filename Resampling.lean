import GlobalBlind
import Lookup

namespace Sparse.Specialize
open Sparse.Affine Sparse.Name Sparse.Inner
variable {n K : Nat}

def lawOn (s : List (Fin n)) (x : Vec n) : Law (Vec n) where
  M := vary s x
  add := varyAdd s x
  mono := varyMono s x
  scale := by
    intro f k
    induction s generalizing x with
    | nil => rfl
    | cons i s ih => rw [vary,vary,ih,ih,Nat.add_mul]

theorem swap (s : List (Fin n)) (i : Fin n) (h : i ∉ s) (f : Vec n → Nat) (x : Vec n) :
    vary s x (fun y => f (toggle y i)) = vary s (toggle x i) f := by
  induction s generalizing x with
  | nil => rfl
  | cons j s ih =>
    simp at h
    change vary s (Name.set j x false) _ + vary s (Name.set j x true) _ =
      vary s (Name.set j (toggle x i) false) f + vary s (Name.set j (toggle x i) true) f
    rw [ih h.2,ih h.2,commute _ _ _ h.1,commute _ _ _ h.1]

theorem fairOn (s : List (Fin n)) (x : Vec n) : localFair (lawOn s x) s := by
  intro i hi f
  change vary s x (fun y => f (toggle y i)) = vary s x f
  induction s generalizing x with
  | nil => contradiction
  | cons j s ih =>
    by_cases h : i ∈ s
    · rw [vary,vary,ih _ h,ih _ h]
    have e := (List.mem_cons.mp hi).resolve_right h
    subst j
    change vary s (Name.set i x false) _ + vary s (Name.set i x true) _ =
      vary s (Name.set i x false) f + vary s (Name.set i x true) f
    rw [swap _ _ h,swap _ _ h,freshFlip,freshFlip]
    exact Nat.add_comm _ _

theorem scaledOn (s t : List (Fin n)) (sub : t ⊆ s) (bound : s.length ≤ K)
    (boundT : t.length ≤ K) (x : Vec n) (f : Vec n → Nat) (h : Local t f) :
    2^(K-s.length)*vary s x f = 2^(K-t.length)*vary t x f := by
  have a := partialAvg (lawOn s x) t (fun i hi => fairOn _ _ i (sub hi)) f
  have c : (fun y => vary t y f) = fun _ => vary t x f :=
    funext fun _ => varySame _ _ _ _ (fun u v _ k => h u v k)
  rw [c,constM] at a
  have m : mass (lawOn s x) = 2^s.length := by
    change vary s x (fun _ => 1) = _
    rw [varyConst,Nat.mul_one]
  rw [m] at a
  have u := congrArg (fun r => 2^(K-s.length)*(2^(K-t.length)*r)) a
  change 2^(K-s.length)*(2^(K-t.length)*(2^s.length*vary t x f)) =
    2^(K-s.length)*(2^(K-t.length)*(vary s x f*2^t.length)) at u
  rw [Nat.mul_left_comm (2^(K-s.length)),← Nat.mul_assoc (2^(K-s.length)),
      ← Nat.pow_add,Nat.sub_add_cancel bound,Nat.mul_comm (vary s x f),
      ← Nat.mul_assoc (2^(K-t.length)) (2^t.length),← Nat.pow_add,Nat.sub_add_cancel boundT,
      Nat.mul_left_comm _ (2^K),Nat.mul_left_comm (2^(K-s.length))] at u
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) (n:=K)) u.symm

end Sparse.Specialize
#print axioms Sparse.Specialize.swap
#print axioms Sparse.Specialize.fairOn
#print axioms Sparse.Specialize.scaledOn
