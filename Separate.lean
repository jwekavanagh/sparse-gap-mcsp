import System

namespace Sparse.Cut
open Sparse.Elim Sparse.Pack
variable {ι β : Type}

def vals (x : ι → Bool) : (a : Active ι) → Data ι a → Data Bool a
  | .single, i => x i
  | .inv a, d | .pass a _, d | .phase a _, d => vals x a d
  | .parity a b, d | .meet a b, d => (vals x a d.1, vals x b d.2)

def pairs : (a : Active ι) → Data ι a → Data β a → List (ι × β)
  | .single, i, b => [(i,b)]
  | .inv a, d, v | .pass a _, d, v | .phase a _, d, v => pairs a d v
  | .parity a b, d, v | .meet a b, d, v => pairs a d.1 v.1 ++ pairs b d.2 v.2

def labels : (a : Active ι) → Data ι a → List ι
  | .single, i => [i]
  | .inv a, d | .pass a _, d | .phase a _, d => labels a d
  | .parity a b, d | .meet a b, d => labels a d.1 ++ labels b d.2

theorem keys (a : Active ι) (d : Data ι a) (v : Data β a) :
    (pairs a d v).map Prod.fst = labels a d := by
  induction a with
  | single => first | rfl | exact List.forall_mem_singleton
  | inv a ih | phase a _ ih | pass a _ ih => exact ih d v
  | parity a b ih jh | meet a b ih jh => simp only [ih,jh,List.map_append,labels,pairs]

theorem price (a : Active ι) (d : Data ι a) (v : Data (Expr ι) a) (w : ι → Nat) :
    ((pairs a d v).map fun z => weight w z.2).sum = paid w a v := by
  induction a with
  | single => first | rfl | exact List.forall_mem_singleton
  | inv a ih | phase a _ ih | pass a _ ih => exact ih d v
  | parity a b ih jh | meet a b ih jh => simp only [ih,jh,List.map_append,paid,pairs,List.sum_append]

theorem assignment (a : Active ι) (d : Data ι a) (v : Data Bool a) (y : ι → Bool) :
    (∀ z ∈ pairs a d v, y z.1 = z.2) ↔ vals y a d = v := by
  induction a with
  | single => first | rfl | exact List.forall_mem_singleton
  | inv a ih | phase a _ ih | pass a _ ih => exact ih d v
  | parity a b ih jh | meet a b ih jh =>
    simp only [ih,jh,pairs,vals,List.forall_mem_append]
    exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

theorem predicted (a : Active ι) (d : Data ι a) (v : Data (Expr ι) a)
    (x y : ι → Bool) :
    (∀ z ∈ pairs a d v, y z.1 = ev x z.2) ↔ vals y a d = applySol x a v := by
  induction a with
  | single => first | rfl | exact List.forall_mem_singleton
  | inv a ih | phase a _ ih | pass a _ ih => exact ih d v
  | parity a b ih jh | meet a b ih jh =>
    simp only [ih,jh,pairs,vals,List.forall_mem_append,applySol]
    exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

inductive Piece (ι : Type) where
  | plain (e : Expr ι)
  | priv (a : Active ι) (d : Data ι a)

def join (b : Bool) : Piece ι → Piece ι → Piece ι
  | .plain e, .plain f => .plain (if b then .mul e f else .xor e f)
  | .priv a d, .plain f | .plain f, .priv a d =>
    if b then .priv (.pass a f) d else .priv (.phase a f) d
  | .priv a d, .priv c v =>
    if b then .priv (.meet a c) (d,v) else .priv (.parity a c) (d,v)

def flip : Piece ι → Piece ι
  | .plain e => .plain (.inv e)
  | .priv a d => .priv (.inv a) d

def separate (p : ι → Bool) : Expr ι → Piece ι
  | .lit i => if p i then .priv .single i else .plain (.lit i)
  | .con b => .plain (.con b)
  | .inv e => flip (separate p e)
  | .mul e f => join true (separate p e) (separate p f)
  | .xor e f => join false (separate p e) (separate p f)

def value (x y : ι → Bool) : Piece ι → Bool
  | .plain e => ev x e
  | .priv a d => read x a (vals y a d)

def inside : Piece ι → List ι
  | .plain _ => []
  | .priv a d => labels a d

def outside (w : ι → Nat) : Piece ι → Nat
  | .plain e => weight w e
  | .priv a _ => ports w a

theorem joinValue (x y : ι → Bool) (b : Bool) (s t : Piece ι) :
    value x y (join b s t) = if b then value x y s && value x y t
      else value x y s ^^ value x y t := by
  cases s <;> cases t <;> cases b <;>
    simp [value,join,ev,Elim.read,vals,Bool.and_comm,Bool.xor_comm]

theorem joinCost (w : ι → Nat) (b : Bool) (s t : Piece ι) :
    inside (join b s t) = inside s ++ inside t ∧
    outside w (join b s t) = outside w s + outside w t := by
  cases s <;> cases t <;> cases b <;>
    simp [inside,outside,join,labels,ports,weight,Nat.add_comm]

def mix (p x y : ι → Bool) (i : ι) := if p i then y i else x i

theorem semantics (p x y : ι → Bool) (e : Expr ι) :
    value x y (separate p e) = ev (mix p x y) e := by
  induction e with
  | lit i => cases h : p i <;> simp [separate,h,value,ev,Elim.read,vals,mix]
  | con => rfl
  | inv e ih =>
    simp only [separate,ev,← ih]
    cases separate p e <;> rfl
  | xor e f ih jh | mul e f ih jh => simp [separate,joinValue,ih,jh,ev]

theorem partition (p : ι → Bool) (w : ι → Nat) (e : Expr ι) :
    ((inside (separate p e)).map w).sum = weight (fun i => if p i then w i else 0) e ∧
    outside w (separate p e) = weight (fun i => if p i then 0 else w i) e := by
  induction e with
  | lit i => cases h : p i <;> simp [separate,h,inside,outside,weight,labels,ports]
  | con => exact ⟨rfl,rfl⟩
  | inv e ih =>
    simp only [separate,weight]
    cases h : separate p e <;> rw [h] at ih <;> exact ih
  | xor e f ih jh | mul e f ih jh =>
    simp [separate,(joinCost w _ _ _).1,(joinCost w _ _ _).2,
      List.sum_append,ih.1,ih.2,jh.1,jh.2,weight]

end Sparse.Cut
#print axioms Sparse.Cut.keys
#print axioms Sparse.Cut.price
#print axioms Sparse.Cut.assignment
#print axioms Sparse.Cut.predicted
#print axioms Sparse.Cut.joinValue
#print axioms Sparse.Cut.joinCost
#print axioms Sparse.Cut.semantics
#print axioms Sparse.Cut.partition
