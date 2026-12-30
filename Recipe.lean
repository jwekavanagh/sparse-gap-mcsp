import Incidences

namespace Sparse.Split
open Sparse.Affine Sparse.Elim Sparse.Fold
variable {n : Nat} {η : Type}

inductive Recipe (n : Nat) (η : Type) where
  | bottom (s : Segment n) (u : η)
  | top (s : Segment n) (g : Bool) (l r : Recipe n η)
  | plain (e : Expr (Fin n))

def value (x : Vec n) (z : η → Bool) : Recipe n η → Bool
  | .bottom s u => interpret s x (z u)
  | .top s g l r => interpret s x (op g (value x z l) (value x z r))
  | .plain e => ev x e

def invert : Recipe n η → Recipe n η
  | .bottom s u => .bottom (.neg s) u
  | .top s g l r => .top (.neg s) g l r
  | .plain e => .plain (.inv e)

def extend (g : Bool) (e : Expr (Fin n)) : Recipe n η → Recipe n η
  | .bottom s u => .bottom (.gate g s e) u
  | .top s f l r => .top (.gate g s e) f l r
  | .plain a => .plain (if g then .mul a e else .xor a e)

def merge (g : Bool) : Recipe n η → Recipe n η → Recipe n η
  | .plain e, a => extend g e a
  | a, .plain e => extend g e a
  | a, b => .top .hole g a b

def split : Expr (Fin n ⊕ η) → Recipe n η
  | .lit (.inl i) => .plain (.lit i)
  | .lit (.inr u) => .bottom .hole u
  | .con v => .plain (.con v)
  | .inv a => invert (split a)
  | .mul a b => merge true (split a) (split b)
  | .xor a b => merge false (split a) (split b)

theorem extendEval (g : Bool) (x : Vec n) (z : η → Bool) (e : Expr (Fin n)) (a : Recipe n η) :
    value x z (extend g e a) = op g (value x z a) (ev x e) := by
  cases a <;> cases g <;> rfl

theorem mergeEval (g : Bool) (x : Vec n) (z : η → Bool) (a b : Recipe n η) :
    value x z (merge g a b) = op g (value x z a) (value x z b) := by
  cases a with
  | plain e =>
    rw [merge,extendEval,value]
    exact (by decide : ∀ g a b, op g a b = op g b a) _ _ _
  | bottom | top =>
    cases b with
    | plain e => rfl
    | bottom | top => rfl

theorem sound (x : Vec n) (z : η → Bool) (e : Expr (Fin n ⊕ η)) :
    value x z (split e) = ev (Sum.elim x z) e := by
  induction e with
  | lit i => cases i <;> rfl
  | con => rfl
  | inv a ih =>
    rw [split,ev,← ih]
    cases split a <;> rfl
  | mul a b ih il | xor a b ih il => rw [split,mergeEval,ih,il];rfl

structure Node (n : Nat) (η : Type) where
  expr : Segment n
  feed : Vec n → (η → Bool) → Bool
  bottom : Nat

def head : Recipe n η → Node n η
  | .plain e => ⟨.closed e,fun _ _ => false,0⟩
  | .bottom s u => ⟨s,fun _ z => z u,1⟩
  | .top s g l r => ⟨s,fun x z => op g (value x z l) (value x z r),0⟩

def listing : Recipe n η → List (Node n η)
  | .top s g l r => head (.top s g l r) :: (listing l ++ listing r)
  | .bottom s u => [head (.bottom s u)]
  | .plain e => [head (.plain e)]

def count (w : Fin n → Nat) (a : Recipe n η) :=
  ((listing a).map fun u => ((args u.expr).map w).sum).sum

def blanks (a : Recipe n η) := ((listing a).map Node.bottom).sum

theorem plainWeight (w : Fin n → Nat) (a : Expr (Fin n)) :
    ((Cut.leaves a).map w).sum = weight w a := by
  induction a <;> simp_all [Cut.leaves,weight,List.sum_append]

theorem countExtend (w : Fin n → Nat) (g : Bool) (e : Expr (Fin n)) (a : Recipe n η) :
    count w (extend g e a) = count w a + weight w e := by
  cases a <;> cases g <;>
    simp [count,extend,listing,head,args,Cut.leaves,List.sum_append,plainWeight] <;> omega

theorem countMerge (w : Fin n → Nat) (g : Bool) (a b : Recipe n η) :
    count w (merge g a b) = count w a + count w b := by
  cases a with
  | plain e =>
    rw [merge,countExtend,Nat.add_comm]
    simp [count,listing,head,args,plainWeight]
  | bottom | top =>
    cases b with
    | plain e => rw [merge,countExtend];simp [count,listing,head,args,plainWeight];simp
    | bottom | top => simp [merge,count,listing,head,args,List.sum_append,Nat.add_assoc]

theorem uses (w : Fin n → Nat) (e : Expr (Fin n ⊕ η)) :
    count w (split e) = weight (Sum.elim w (fun _ => 0)) e := by
  induction e with
  | lit i => cases i <;> simp [count,split,listing,head,args,Cut.leaves,weight]
  | con => rfl
  | inv a ih =>
    rw [split,weight,← ih]; cases split a <;> rfl
  | mul a b ih il | xor a b ih il => rw [split,countMerge,weight,ih,il]


def ordinaryOnly : Recipe n η → Bool
  | .plain _ => true
  | _ => false

def Tight (a : Recipe n η) :=
  (listing a).length + 1 = 2 * blanks a + 2 * bit (ordinaryOnly a)

theorem stableExtend (g : Bool) (e : Expr (Fin n)) (a : Recipe n η) :
    blanks (extend g e a) = blanks a ∧ ((listing (extend g e a)).length = (listing a).length) ∧
      ordinaryOnly (extend g e a) = ordinaryOnly a := by
  cases a <;> exact ⟨rfl,rfl,rfl⟩

theorem mergeInfo (g : Bool) (a b : Recipe n η) (ha : Tight a) (hb : Tight b) :
    blanks (merge g a b) = blanks a + blanks b ∧ Tight (merge g a b) := by
  have e (u : Expr (Fin n)) (r : Recipe n η) (h : Tight r) :
      blanks (extend g u r) = blanks r + blanks (Recipe.plain (η:=η) u) ∧ Tight (extend g u r) := by
    obtain ⟨v,t,k⟩ := stableExtend g u r
    unfold Tight; rw [v,t,k];exact ⟨rfl,h⟩
  cases a with
  | plain u => rw [merge,Nat.add_comm];exact e u b hb
  | bottom | top =>
    cases b with
    | plain u => simp only [merge];exact e u _ ha
    | bottom | top =>
      simp only [Tight,merge,blanks,listing,head,List.map_cons,List.sum_cons,List.map_append,
        List.sum_append,List.length_cons,List.length_append,ordinaryOnly,bit,Bool.false_eq_true,
        ↓reduceIte] at ha hb ⊢ <;> constructor <;> omega

def holes (e : Expr (Fin n ⊕ η)) :=
  weight (Sum.elim (fun _ => 0) (fun _ => 1)) e

theorem statistics (e : Expr (Fin n ⊕ η)) :
    blanks (split e) = holes e ∧ Tight (split e) := by
  induction e with
  | lit i => cases i <;> exact ⟨rfl,rfl⟩
  | con => exact ⟨rfl,rfl⟩
  | inv a ih =>
    rw [split]
    unfold Tight
    unfold Tight at ih
    cases v : split a <;> rw [v] at ih <;> exact ih
  | mul a b ih il | xor a b ih il =>
    rw [split]
    have h (g) := mergeInfo g _ _ ih.2 il.2
    simp only [(h _).1,(h _).2,ih.1,il.1,holes,weight,and_self]

theorem sizeBound (e : Expr (Fin n ⊕ η)) :
    (listing (split e)).length ≤ 2 * holes e + (if holes e = 0 then 1 else 0) := by
  obtain ⟨v,t⟩ := statistics e
  unfold Tight at t
  rw [v] at t
  cases h : split e with
  | plain u => simp [listing];split <;> omega
  | bottom | top =>
    rw [h] at t
    simp only [ordinaryOnly,bit,Bool.false_eq_true,↓reduceIte] at t
    omega

end Sparse.Split
#print axioms Sparse.Split.extendEval
#print axioms Sparse.Split.mergeEval
#print axioms Sparse.Split.sound
#print axioms Sparse.Split.plainWeight
#print axioms Sparse.Split.countExtend
#print axioms Sparse.Split.countMerge
#print axioms Sparse.Split.uses
#print axioms Sparse.Split.stableExtend
#print axioms Sparse.Split.mergeInfo
#print axioms Sparse.Split.statistics
#print axioms Sparse.Split.sizeBound
