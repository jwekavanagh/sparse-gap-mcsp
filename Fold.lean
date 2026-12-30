import TreeBound
import Pins

namespace Sparse.Fold
open Sparse.Affine Sparse.Elim
variable {n : Nat}

abbrev Plain (n : Nat) := Bool ⊕ Form n

def result (x : Vec n) : Plain n → Bool
  | .inl v => v
  | .inr f => (run x f).v

def keys : Plain n → List (Fin n)
  | .inl _ => []
  | .inr f => labels f

def flip : Plain n → Plain n
  | .inl v => .inl (!v)
  | .inr f => .inr (.inv f)

def op (g a b : Bool) := if g then a && b else a ^^ b

def branch (g : Bool) (a b : Form n) := if g then Form.prod a b else Form.sum a b

def literal (g v : Bool) (a : Plain n) :=
  if g then (if v then a else .inl false) else (if v then flip a else a)

def pair (g : Bool) : Plain n → Plain n → Plain n
  | .inl v, a => literal g v a
  | .inr f, .inl v => literal g v (.inr f)
  | .inr f, .inr a => .inr (branch g f a)

theorem resultFlip (x : Vec n) (a : Plain n) : result x (flip a) = !result x a := by
  cases a <;> rfl

theorem keysFlip (a : Plain n) : keys (flip a) = keys a := by cases a <;> rfl

theorem resultLiteral (x : Vec n) (g v : Bool) (a : Plain n) :
    result x (literal g v a) = op g v (result x a) := by
  cases g <;> cases v <;> simp [literal,op,resultFlip] <;> rfl

theorem resultPair (x : Vec n) (g : Bool) (a b : Plain n) :
    result x (pair g a b) = op g (result x a) (result x b) := by
  cases a with
  | inl v => exact resultLiteral _ _ _ _
  | inr f =>
    cases b with
    | inl v => rw [pair,resultLiteral,result];exact (by decide : ∀ g a b, op g a b = op g b a) _ _ _
    | inr b => cases g <;> rfl

theorem keysPair (g : Bool) (a b : Plain n) :
    (keys (pair g a b)).Sublist (keys a ++ keys b) := by
  cases a <;> cases b <;> cases g <;>
    simp only [pair,literal,branch,Bool.false_eq_true,↓reduceIte] <;>
    (try split) <;> simp [flip,keys,labels]

def fold (keep : Fin n → Bool) (x : Vec n) : Expr (Fin n) → Plain n
  | .lit i => if keep i then .inr (.var i) else .inl (x i)
  | .con v => .inl v
  | .inv a => flip (fold keep x a)
  | .xor a b => pair false (fold keep x a) (fold keep x b)
  | .mul a b => pair true (fold keep x a) (fold keep x b)

theorem correct (k : Fin n → Bool) (x : Vec n) (a : Expr (Fin n)) :
    result x (fold k x a) = ev x a := by
  induction a with
  | lit i => cases e : k i <;> simp only [fold,e,Bool.false_eq_true,↓reduceIte] <;> rfl
  | con => rfl
  | inv a ih => rw [fold,resultFlip,ih];rfl
  | xor a b ih il | mul a b ih il => rw [fold,resultPair,ih,il];rfl

theorem stable (k : Fin n → Bool) (x y : Vec n) (a : Expr (Fin n))
    (h : ∀ i ∈ Cut.leaves a, k i = false → x i = y i) :
    fold k x a = fold k y a := by
  induction a with
  | lit i =>
    cases e : k i with
    | true => simp [fold,e]
    | false => simp [fold,e,h i (by simp [Cut.leaves]) e]
  | con => rfl
  | inv a ih => rw [fold,fold,ih h]
  | xor a b ih il | mul a b ih il =>
    rw [Cut.leaves,List.forall_mem_append] at h
    rw [fold,fold,ih h.1,il h.2]

theorem remaining (k : Fin n → Bool) (x : Vec n) (a : Expr (Fin n)) :
    (keys (fold k x a)).Sublist ((Cut.leaves a).filter k) := by
  induction a with
  | lit i => cases e : k i <;> simp [Cut.leaves,fold,e,keys,labels]
  | con => exact List.Sublist.refl _
  | inv a ih => rw [fold,keysFlip];exact ih
  | xor a b ih il | mul a b ih il =>
    rw [fold,Cut.leaves,List.filter_append]
    exact (keysPair _ _ _).trans (ih.append il)

end Sparse.Fold
#print axioms Sparse.Fold.resultFlip
#print axioms Sparse.Fold.keysFlip
#print axioms Sparse.Fold.resultLiteral
#print axioms Sparse.Fold.resultPair
#print axioms Sparse.Fold.keysPair
#print axioms Sparse.Fold.correct
#print axioms Sparse.Fold.stable
#print axioms Sparse.Fold.remaining
