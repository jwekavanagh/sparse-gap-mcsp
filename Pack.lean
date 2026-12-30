import Chain

namespace Sparse.Pack
open Sparse.Elim
variable {α β : Type}

def Packed {α : Type} (K : Nat) : Chain α → Prop
  | .out a => area a < 2*K
  | .letE a t =>
    area a < 2*K ∧ 1 ≤ fan t ∧ (fan t = 1 → K ≤ area a) ∧ Packed K t

def lift (v : α → Expr β) : Option α → Expr (Option β) :=
  push (fun i => sub (fun b => .lit (some b)) (v i)) (.lit none)

theorem liftEv (v : α → Expr β) (x : β → Bool) (b : Bool) :
    (fun i => ev (push x b) (lift v i)) = push (fun i => ev x (v i)) b := by
  funext i
  cases i <;> simp only [lift,push,subEv,ev]

theorem liftWeight (v : α → Expr β) (w : β → Nat) (k : Nat) :
    (fun i => weight (push w k) (lift v i)) = push (fun i => weight w (v i)) k := by
  funext i
  cases i <;> simp only [lift,push,subWeight,weight]

theorem liftArea (v : α → Expr β) :
    (fun i => area (lift v i)) = push (fun i => area (v i)) 0 := by
  funext i
  cases i <;> simp only [lift,push,renameArea,area]

theorem liftMark (v : α → Expr β) :
    (fun i => weight mark (lift v i)) = mark := by
  rw [mark,liftWeight]; simp only [zeroWeight]; rfl

theorem inlineLoad (t : Chain (Option α)) (v : α → Expr β) (a : Expr α)
    (one : fan t = 1) (w : β → Nat) :
    load t (fun i => weight w (push v (sub v a) i)) =
    load (.letE a t) (fun i => weight w (v i)) := by
  have z : (fun i => weight w (push v (sub v a) i)) =
      push (fun i => weight w (v i)) (weight w (sub v a)) := by
    funext i; cases i <;> rfl
  rw [z,split,one,Nat.one_mul,subWeight,load,Nat.add_comm]

theorem inlineSize (t : Chain (Option α)) (v : α → Expr β) (a : Expr α)
    (one : fan t = 1) :
    size t + load t (fun i => area (push v (sub v a) i)) =
    size (.letE a t) + load (.letE a t) (fun i => area (v i)) := by
  have z : (fun i => area (push v (sub v a) i)) =
      push (fun i => area (v i)) (area (sub v a)) := by
    funext i; cases i <;> rfl
  rw [z,split,one,Nat.one_mul,subArea,size,load]; omega

/-- Inline a pending formula only at a unique consumer, until it reaches
the cutoff. At shared gates or a full chunk store a fresh wire.
The size identity charges pending formulas exactly once per use. -/
theorem pack (t : Chain α) (K : Nat) (pos : 0 < K)
    (h : Clean t) (b : Small t) (v : α → Expr β) (short : ∀ i, area (v i) < K) :
    ∃ u : Chain β, Packed K u ∧
      (∀ x, eval u x = eval t (fun i => ev x (v i))) ∧
      (∀ w, load u w = load t (fun i => weight w (v i))) ∧
      size u = size t + load t (fun i => area (v i)) := by
  induction t generalizing β with
  | out a =>
    refine ⟨.out (sub v a),areaBound K v short pos a (by simp only [Small] at b; omega),
      fun x => subEv v x a, fun w => subWeight v w a,subArea v a⟩
  | letE a t ih =>
    by_cases use : fan t = 1 ∧ area (sub v a) < K
    · have bound : ∀ i, area (push v (sub v a) i) < K := by
        rintro (_|i)
        · exact use.2
        · exact short i
      obtain ⟨u,k,e,l,s⟩ := ih h.2 b.2 _ bound
      refine ⟨u,k,?_,fun w => (l w).trans (inlineLoad t v a use.1 w),
        s.trans (inlineSize t v a use.1)⟩
      intro x
      rw [e,eval]
      apply congrArg (eval t)
      funext i; cases i
      · exact subEv v x a
      · rfl
    · have bound : ∀ i, area (lift v i) < K := by
        intro i
        have m := congrFun (liftArea v) i
        cases i <;> simp [push] at m <;> rw [m]
        · exact pos
        · exact short _
      obtain ⟨u,k,e,l,s⟩ := ih h.2 b.2 _ bound
      have r : fan u = fan t := by unfold fan; rw [l,liftMark]
      refine ⟨.letE (sub v a) u,?_,?_,?_,?_⟩
      · rw [Packed,r]
        exact ⟨areaBound K v short pos a b.1,h.1,fun one =>
          Nat.le_of_not_lt (fun z => use ⟨one,z⟩),k⟩
      · intro x
        rw [eval,e,liftEv,subEv,eval]
      · intro w
        rw [load,l,subWeight,liftWeight,load]
      · rw [size,s,liftArea,subArea,size,load]
        omega

def surplus {α : Type} : Chain α → Nat
  | .out _ => 0
  | .letE _ t => fan t - 1 + surplus t

def cuts {α : Type} : Chain α → Nat
  | .out _ => 0
  | .letE _ t => (if fan t = 1 then 1 else 0) + cuts t

theorem cutCount (K : Nat) (t : Chain α) (p : Packed K t) :
    cuts t * K ≤ size t := by
  induction t with
  | out a => simp [cuts,size]
  | letE a t ih =>
    have z := ih p.2.2.2
    have c := p.2.2.1
    rw [cuts,Nat.add_mul,size]
    split <;> simp only [Nat.one_mul,Nat.zero_mul] <;> omega

theorem slotCount (K : Nat) (t : Chain α) (p : Packed K t) :
    load t (fun _ => 1) + surplus t ≤ size t + 1 := by
  induction t with
  | out a => simpa [load,surplus,size] using areaLeaves a
  | letE a t ih =>
    have z := ih p.2.2.2
    have s := p.2.1
    have u := areaLeaves a
    have eq {γ : Type} : @push γ Nat (fun _ => 1) 1 = (fun _ : Option γ => 1) := by
      funext i; cases i <;> rfl
    have r := split t (fun _ => 1) 1
    simp only [eq,Nat.mul_one] at r
    rw [load,surplus,size]
    omega

theorem boundedForest {g : Nat} {f : (α → Bool) → Bool}
    (c : Circuit α g f) (K : Nat) (p : 0 < K) :
    ∃ t : Chain α, eval t = f ∧ Packed K t ∧ size t ≤ g ∧ cuts t * K ≤ g ∧
      load t (fun _ => 1) + surplus t ≤ g+1 := by
  obtain ⟨q,e,h,b,r⟩ := normalize c
  obtain ⟨t,a,d,_,s⟩ := pack q K p h b Expr.lit (fun _ => p)
  simp only [area,zeroLoad,Nat.add_zero] at s
  refine ⟨t,?_,a,by omega,Nat.le_trans (cutCount K t a) (by omega),
    Nat.le_trans (slotCount K t a) (by omega)⟩
  funext x
  rw [d,← e]; rfl

end Sparse.Pack
#print axioms Sparse.Pack.liftEv
#print axioms Sparse.Pack.liftWeight
#print axioms Sparse.Pack.liftArea
#print axioms Sparse.Pack.liftMark
#print axioms Sparse.Pack.inlineLoad
#print axioms Sparse.Pack.inlineSize
#print axioms Sparse.Pack.pack
#print axioms Sparse.Pack.cutCount
#print axioms Sparse.Pack.slotCount
#print axioms Sparse.Pack.boundedForest
