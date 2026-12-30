import Proxy

namespace Sparse.Name
open Sparse.Affine
variable {n : Nat} {α β : Type}

def set (i : Fin n) (x : Vec n) (b : Bool) : Vec n := fun j => if j = i then b else x j

def draw (x : Vec n) : List (Fin n) → Law (Vec n)
  | [] => ⟨fun f => f x,fun _ _ => rfl,fun _ _ => rfl,fun _ _ h => h x⟩
  | i::s => cross (draw x s) coin (set i)

theorem commute (x : Vec n) (i j : Fin n) (h : i ≠ j) (b : Bool) :
    toggle (set j x b) i = set j (toggle x i) b := by
  funext k
  by_cases e : k = i
  · subst k; simp [set,toggle,h]
  · simp [set,toggle,e]

theorem freshFlip (x : Vec n) (i : Fin n) (b : Bool) :
    toggle (set i x b) i = set i x (!b) := by
  funext k; by_cases e : k = i <;> simp [set,toggle,e]

theorem symmetric (x : Vec n) (s : List (Fin n)) (i : Fin n) (h : i ∈ s)
    (f : Vec n → Nat) : (draw x s).M (fun y => f (toggle y i)) = (draw x s).M f := by
  induction s generalizing f with
  | nil => contradiction
  | cons j s ih =>
    simp only [draw,cross,coin]
    by_cases e : i = j
    · subst j
      simp only [freshFlip,Bool.not_false,Bool.not_true,Nat.add_comm]
    · simp only [commute _ _ _ e]
      exact ih ((List.mem_cons.mp h).resolve_left e)
        (fun y => f (set j y false) + f (set j y true))

def uniform (n : Nat) := draw (fun _ => false) (List.finRange n)

theorem fairUniform (n : Nat) : Fair (uniform n) :=
  fun i f => symmetric _ _ i (List.mem_finRange i) f

theorem sizeDraw (x : Vec n) (s : List (Fin n)) : mass (draw x s) = 2^s.length := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [draw,crossMass,ih,List.length_cons,Nat.pow_succ]; rfl

theorem sizeUniform (n : Nat) : mass (uniform n) = 2^n := by simp [uniform,sizeDraw]

theorem twoWays (x : Vec n) (i : Fin n) (f : Vec n → Nat) :
    f (set i x false) + f (set i x true) = f x + f (toggle x i) := by
  have e : set i x (x i) = x := by funext j; by_cases h : j = i <;> simp [set,h]
  have d := freshFlip x i (x i)
  rw [e] at d
  cases k : x i <;> simp [k] at e d <;> rw [e,← d] <;> omega

theorem resample (p : Law (Vec n)) (hp : Fair p) (s : List (Fin n)) (f : Vec n → Nat) :
    p.M (fun x => vary s x f) = p.M f * 2^s.length := by
  induction s with
  | nil => simp [vary]
  | cons i s ih =>
    have e : (fun x => vary (i::s) x f) =
        fun x => vary s x f + vary s (toggle x i) f :=
      funext fun x => twoWays x i (fun y => vary s y f)
    rw [e,p.add,hp i (fun x => vary s x f),ih,List.length_cons,Nat.pow_succ,← Nat.mul_assoc]
    omega

theorem localModel (p : Law (Vec n)) (hp : Fair p) (s : List (Fin n))
    (f : Vec n → α) (q : Law α) (h : Model s f q) (nd : s.Nodup) (g : α → Nat) :
    p.M (fun x => g (f x)) * 2^s.length = mass p * q.M g := by
  rw [← resample p hp]
  simp only [h.2 nd _ g,constM]

end Sparse.Name
#print axioms Sparse.Name.commute
#print axioms Sparse.Name.freshFlip
#print axioms Sparse.Name.symmetric
#print axioms Sparse.Name.fairUniform
#print axioms Sparse.Name.sizeDraw
#print axioms Sparse.Name.sizeUniform
#print axioms Sparse.Name.twoWays
#print axioms Sparse.Name.resample
#print axioms Sparse.Name.localModel
