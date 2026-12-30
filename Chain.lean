import Mask

namespace Sparse.Pack
open Sparse.Elim
variable {α β γ : Type}

def push (f : α → β) (b : β) : Option α → β
  | none => b
  | some i => f i

def mark : Option α → Nat := push (fun _ => 0) 1

/-- A topologically ordered forest. Each root introduces one new
reusable Boolean value, visible only in subsequent formulas. -/
inductive Chain : Type → Type 1 where
  | out {α : Type} (a : Expr α) : Chain α
  | letE {α : Type} (a : Expr α) (tail : Chain (Option α)) : Chain α

def eval {α : Type} : Chain α → (α → Bool) → Bool
  | .out a, x => ev x a
  | .letE a t, x => eval t (push x (ev x a))

def size {α : Type} : Chain α → Nat
  | .out a => area a
  | .letE a t => area a + size t

def load {α : Type} : Chain α → (α → Nat) → Nat
  | .out a, w => weight w a
  | .letE a t, w => weight w a + load t (push w 0)

def fan (t : Chain (Option α)) := load t mark

def Clean {α : Type} : Chain α → Prop
  | .out _ => True
  | .letE _ t => 1 ≤ fan t ∧ Clean t

def Small {α : Type} : Chain α → Prop
  | .out a => area a = 0
  | .letE a t => area a ≤ 1 ∧ Small t

theorem loadAdd (t : Chain α) (u v : α → Nat) :
    load t (fun i => u i + v i) = load t u + load t v := by
  induction t with
  | out a => exact weightAdd u v a
  | letE a t h =>
    have eq : push (fun i => u i + v i) 0 = fun i => push u 0 i + push v 0 i := by
      funext i; cases i <;> rfl
    simp only [load,eq,weightAdd,h]
    omega

theorem loadMul (t : Chain α) (u : α → Nat) (k : Nat) :
    load t (fun i => u i * k) = load t u * k := by
  induction t with
  | out a => exact weightMul u k a
  | letE a t h =>
    have eq : push (fun i => u i * k) 0 = fun i => push u 0 i * k := by
      funext i; cases i <;> simp [push]
    simp only [load,eq,weightMul,h,Nat.add_mul]

theorem split (t : Chain (Option α)) (u : α → Nat) (k : Nat) :
    load t (push u k) = load t (push u 0) + fan t * k := by
  have eq : push u k = fun i => push u 0 i + mark i * k := by
    funext i; cases i <;> simp [push,mark]
  rw [eq,loadAdd,loadMul]; rfl

theorem zeroWeight (a : Expr α) : weight (fun _ => 0) a = 0 := by
  induction a <;> simp_all [weight]

theorem zeroLoad (t : Chain α) : load t (fun _ => 0) = 0 := by
  simpa using loadMul t (fun _ => 0) 0

theorem weightAgree (a : Expr α) (x y : α → Bool) (w : α → Nat)
    (h : weight w a = 0) (agree : ∀ i, w i = 0 → x i = y i) :
    ev x a = ev y a := by
  induction a with
  | lit i => exact agree i h
  | con _ => rfl
  | inv a ih => exact congrArg Bool.not (ih h)
  | xor a b ha hb | mul a b ha hb =>
    simp only [weight] at h
    simp only [ev, ha (by omega), hb (by omega)]

theorem loadAgree (t : Chain α) (x y : α → Bool) (w : α → Nat)
    (h : load t w = 0) (agree : ∀ i, w i = 0 → x i = y i) :
    eval t x = eval t y := by
  induction t with
  | out a => exact weightAgree a x y w h agree
  | letE a t ih =>
    simp only [load] at h
    apply ih _ _ (push w 0) (by omega)
    rintro (_|i) e
    · exact weightAgree a x y w (by omega) agree
    · exact agree i e

def rename {α β : Type} (t : Chain α) (f : α → β) : Chain β :=
  match t with
  | .out a => .out (sub (fun i => .lit (f i)) a)
  | .letE a t => .letE (sub (fun i => .lit (f i)) a) (rename t (Option.map f))

theorem renameLoad (t : Chain α) (f : α → β) (w : β → Nat) :
    load (rename t f) w = load t (fun i => w (f i)) := by
  induction t generalizing β with
  | out a => exact subWeight _ _ _
  | letE a t ih =>
    have eq : (fun i => push w 0 (Option.map f i)) = push (fun i => w (f i)) 0 := by
      funext i; cases i <;> rfl
    simp only [rename,load,subWeight,weight,ih,eq]

theorem renameEval (t : Chain α) (f : α → β) (x : β → Bool) :
    eval (rename t f) x = eval t (fun i => x (f i)) := by
  induction t generalizing β with
  | out a => exact subEv _ _ _
  | letE a t ih =>
    simp only [rename,eval,subEv,ev,ih]
    apply congrArg (eval t)
    funext i; cases i <;> rfl

theorem renameArea (a : Expr α) (f : α → β) :
    area (sub (fun i => .lit (f i)) a) = area a := by
  rw [subArea]; simp only [area,zeroWeight,Nat.add_zero]

theorem renameShape (t : Chain α) (f : α → β) (h : Clean t) (b : Small t) :
    Clean (rename t f) ∧ Small (rename t f) ∧ size (rename t f) = size t := by
  induction t generalizing β with
  | out a => simp only [rename,Clean,Small,size,renameArea]; exact ⟨trivial,b,trivial⟩
  | letE a t ih =>
    obtain ⟨k,d,e⟩ := ih (Option.map f) h.2 b.2
    have w : (fun i => mark (Option.map f i)) = @mark _ := by funext i; cases i <;> rfl
    simp only [rename,Clean,Small,size,renameArea,fan,renameLoad,w,e]
    exact ⟨⟨h.1,k⟩,⟨b.1,d⟩,trivial⟩

/-- Remove unused nodes in reverse topological order. A unary node
is represented by an edge phase or a constant. No bound on fanout, witness count or depth is needed. -/
theorem normalize {g : Nat} {f : (α → Bool) → Bool} (c : Circuit α g f) :
    ∃ t : Chain α, eval t = f ∧ Clean t ∧ Small t ∧ size t ≤ g := by
  induction c with
  | out i p =>
    obtain ⟨a,h,e⟩ := unary i p
    exact ⟨.out a,funext e,trivial,h,Nat.le_of_eq h⟩
  | gate i j p _ ih =>
    obtain ⟨t,r,h,b,l⟩ := ih
    obtain ⟨a,z,e⟩ := masks i j p
    by_cases live : 1 ≤ fan t
    · refine ⟨.letE a t,?_,⟨live,h⟩,⟨z,b⟩,by simp only [size];omega⟩
      funext x
      rw [eval,e,r]
      rfl
    · let d := push id i
      obtain ⟨k,m,s⟩ := renameShape t d h b
      refine ⟨rename t d,?_,k,m,by omega⟩
      funext x
      rw [renameEval, ← r]
      apply loadAgree _ _ _ mark (show fan t = 0 by omega)
      rintro (_|u) hu
      · contradiction
      · rfl

end Sparse.Pack
#print axioms Sparse.Pack.loadAdd
#print axioms Sparse.Pack.loadMul
#print axioms Sparse.Pack.split
#print axioms Sparse.Pack.zeroWeight
#print axioms Sparse.Pack.zeroLoad
#print axioms Sparse.Pack.weightAgree
#print axioms Sparse.Pack.loadAgree
#print axioms Sparse.Pack.renameLoad
#print axioms Sparse.Pack.renameEval
#print axioms Sparse.Pack.renameArea
#print axioms Sparse.Pack.renameShape
#print axioms Sparse.Pack.normalize
