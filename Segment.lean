import Fold

namespace Sparse.Fold
open Sparse.Affine Sparse.Elim
variable {n : Nat}

def pure : Plain n → Layer n
  | .inl v => .empty (fun _ => v)
  | .inr f => .ordinary f

def invert : Layer n → Layer n
  | .empty g => .empty (fun h => !g h)
  | .ordinary f => .ordinary (.inv f)
  | .path a => .path (.inv a)

def side (g v : Bool) (a : Layer n) : Layer n :=
  if g then (if v then a else .empty (fun _ => false)) else (if v then invert a else a)

def attach (g : Bool) (a : Layer n) (f : Form n) : Layer n :=
  match a with
  | .empty h =>
    if h false = h true then pure (literal g (h false) (.inr f))
    else .path (.start g (h false) f)
  | .ordinary u => .ordinary (branch g u f)
  | .path t => if g then .path (.prod t f) else .path (.sum t f)

def combine (g : Bool) (a : Layer n) : Plain n → Layer n
  | .inl v => side g v a
  | .inr f => attach g a f

theorem pureEval (x : Vec n) (a : Plain n) (h : Bool) :
    evalLayer (pure a) x h = result x a := by cases a <;> rfl

theorem pureKeys (a : Plain n) : coords (pure a) = keys a := by cases a <;> rfl

theorem invertEval (x : Vec n) (a : Layer n) (h : Bool) :
    evalLayer (invert a) x h = !evalLayer a x h := by cases a <;> rfl

theorem invertKeys (a : Layer n) : coords (invert a) = coords a := by cases a <;> rfl

theorem combineEval (x : Vec n) (g : Bool) (a : Layer n) (b : Plain n) (h : Bool) :
    evalLayer (combine g a b) x h = op g (evalLayer a x h) (result x b) := by
  cases b with
  | inl v =>
    cases g <;> cases v <;> simp [combine,side,op,invertEval,result] <;> rfl
  | inr f =>
    cases a with
    | ordinary u => cases g <;> rfl
    | path t => cases g <;> rfl
    | empty z =>
      rw [combine,attach]
      split
      · next e =>
          rw [pureEval,resultLiteral]
          change op g (z false) _ = op g (z h) _
          cases h
          · rfl
          rw [e]
      · next e =>
          have t : (h ^^ z false) = z h := by
            cases h <;> cases p : z false <;> cases q : z true <;> simp_all
          change op g (result x (.inr f)) (h ^^ z false) = op g (z h) _
          rw [t];exact (by decide : ∀ g a b, op g a b = op g b a) _ _ _

theorem combineKeys (g : Bool) (a : Layer n) (b : Plain n) :
    (coords (combine g a b)).Sublist (coords a ++ keys b) := by
  cases b with
  | inl v =>
    cases g <;> cases v <;> simp [combine,side,invertKeys,keys] <;> exact List.nil_sublist _
  | inr f =>
    cases a with
    | ordinary u => cases g <;> exact List.Sublist.refl _
    | path t => cases g <;> exact List.Sublist.refl _
    | empty h =>
      rw [combine,attach]
      split
      · rw [pureKeys]
        exact keysPair g (.inl (h false)) (.inr f)
      exact List.Sublist.refl _

inductive Segment (n : Nat) where
  | hole
  | closed (e : Expr (Fin n))
  | neg (a : Segment n)
  | gate (g : Bool) (a : Segment n) (e : Expr (Fin n))

def args : Segment n → List (Fin n)
  | .hole => []
  | .closed e => Cut.leaves e
  | .neg a => args a
  | .gate _ a e => args a ++ Cut.leaves e

def interpret : Segment n → Fn n
  | .hole => fun _ h => h
  | .closed e => fun x _ => ev x e
  | .neg a => fun x h => !interpret a x h
  | .gate g a e => fun x h => op g (interpret a x h) (ev x e)

def simplify (k : Fin n → Bool) (x : Vec n) : Segment n → Layer n
  | .hole => .empty id
  | .closed e => pure (fold k x e)
  | .neg a => invert (simplify k x a)
  | .gate g a e => combine g (simplify k x a) (fold k x e)

theorem interpretAt (a : Segment n) (k : Fin n → Bool) (x : Vec n) :
    evalLayer (simplify k x a) x = interpret a x := by
  funext h
  induction a with
  | hole => rfl
  | closed e => rw [simplify,pureEval,correct];rfl
  | neg a ih => rw [simplify,invertEval,ih];rfl
  | gate g a e ih => rw [simplify,combineEval,ih,correct];rfl

theorem survivors (a : Segment n) (k : Fin n → Bool) (x : Vec n) :
    (coords (simplify k x a)).Sublist ((args a).filter k) := by
  induction a with
  | hole => exact List.Sublist.refl _
  | closed e => rw [simplify,pureKeys];exact remaining _ _ _
  | neg a ih => rw [simplify,invertKeys];exact ih
  | gate g a e ih =>
    rw [args,List.filter_append,simplify]
    exact (combineKeys _ _ _).trans (ih.append (remaining k x e))

theorem fixed (a : Segment n) (k : Fin n → Bool) (x y : Vec n)
    (h : ∀ i ∈ args a, k i = false → x i = y i) : simplify k x a = simplify k y a := by
  induction a with
  | hole => rfl
  | closed e => rw [simplify,simplify,stable k x y e h]
  | neg a ih => rw [simplify,simplify,ih h]
  | gate g a e ih =>
    rw [args,List.forall_mem_append] at h
    rw [simplify,simplify,ih h.1,stable k x y e h.2]

end Sparse.Fold
#print axioms Sparse.Fold.pureEval
#print axioms Sparse.Fold.pureKeys
#print axioms Sparse.Fold.invertEval
#print axioms Sparse.Fold.invertKeys
#print axioms Sparse.Fold.combineEval
#print axioms Sparse.Fold.combineKeys
#print axioms Sparse.Fold.interpretAt
#print axioms Sparse.Fold.survivors
#print axioms Sparse.Fold.fixed
