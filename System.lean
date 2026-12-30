import Slots

namespace Sparse.Pack
open Sparse.Elim
variable {α β : Type}

/-- Root labels of all nonterminal trees, including artificial cuts. -/
@[reducible] def Wire {α : Type} : Chain α → Type
  | .out _ => Empty
  | .letE _ t => Option (Wire t)

def trace {α : Type} : (t : Chain α) → (α → Bool) → Wire t → Bool
  | .out _, _, i => nomatch i
  | .letE a t, x, i => push (trace t (push x (ev x a))) (ev x a) i

/-- A terminal check demands true. A named check demands the value of
its target. Targets are kept separate from argument occurrences. -/
structure Check (β : Type) where
  target : Option β
  rhs : Expr β

def demands {α : Type} (t : Chain α) (src : α → β) (tag : Wire t → β) :
    List (Check β) :=
  match t with
  | .out a => [⟨none,sub (fun i => .lit (src i)) a⟩]
  | .letE a u =>
    ⟨some (tag none),sub (fun i => .lit (src i)) a⟩ ::
      demands u (push src (tag none)) (fun j => tag (some j))

def Meets (x : β → Bool) (cs : List (Check β)) :=
  ∀ c ∈ cs, ev x c.rhs = push x true c.target

theorem head (x : β → Bool) (c : Check β) (cs : List (Check β)) :
    Meets x (c::cs) ↔ ev x c.rhs = push x true c.target ∧ Meets x cs := by
  simp [Meets]

theorem exactDemands (t : Chain α) (src : α → β) (tag : Wire t → β) (x : β → Bool) :
    Meets x (demands t src tag) ↔
      eval t (fun i => x (src i)) = true ∧
      (∀ j, x (tag j) = trace t (fun i => x (src i)) j) := by
  induction t with
  | out a =>
    rw [demands,head]
    simp only [subEv,ev,eval,push]
    exact ⟨fun h => ⟨h.1,fun j => nomatch j⟩, fun h => ⟨h.1,by simp [Meets]⟩⟩
  | letE a t ih =>
    rw [demands,head,ih]
    simp only [subEv,ev,eval]
    constructor
    · rintro ⟨e,b,k⟩
      have z : (fun i => x (push src (tag none) i)) =
          push (fun i => x (src i)) (ev (fun i => x (src i)) a) := by
        funext i; cases i <;> simp [push,e]
      rw [z] at b k
      refine ⟨b,?_⟩
      rintro (_|j)
      · exact e.symm
      · exact k j
    · rintro ⟨b,k⟩
      have e : x (tag none) = ev (fun i => x (src i)) a := k none
      have z : (fun i => x (push src (tag none) i)) =
          push (fun i => x (src i)) (ev (fun i => x (src i)) a) := by
        funext i; cases i <;> simp [push,e]
      rw [z]
      exact ⟨e.symm,b,fun j => k (some j)⟩

abbrev Label (t : Chain α) := Sum α (Wire t)
def system (t : Chain α) : List (Check (Label t)) := demands t Sum.inl Sum.inr

def Solves (t : Chain α) (x : α → Bool) (z : Wire t → Bool) :=
  Meets (Sum.elim x z) (system t)

theorem graph (t : Chain α) (x : α → Bool) (z : Wire t → Bool) :
    Solves t x z ↔ eval t x = true ∧ z = trace t x := by
  unfold Solves system
  rw [exactDemands]
  exact ⟨fun h => ⟨h.1,funext h.2⟩,fun h => ⟨h.1,congrFun h.2⟩⟩

theorem acceptance {m w} (t : Chain (Source m w)) (x : Fin m → Bool) :
    Accept (eval t) x ↔ ∃ z y, Solves t (feed x z) y := by
  constructor
  · rintro ⟨z,h⟩
    exact ⟨z,_,(graph _ _ _).mpr ⟨h,rfl⟩⟩
  · rintro ⟨z,y,h⟩
    exact ⟨z,((graph _ _ _).mp h).1⟩

/-- Distinct changes to restored roots cannot collapse to the same
projected raw word when using the same witness. -/
theorem distinguish {m w} {t : Chain (Source m w)} {z : Fin w → Bool}
    {x y : Fin m → Bool} {a b : Wire t → Bool}
    (hx : Solves t (feed x z) a) (hy : Solves t (feed y z) b) (d : a ≠ b) : x ≠ y := by
  intro e
  subst y
  exact d (((graph _ _ _).mp hx).2.trans ((graph _ _ _).mp hy).2.symm)

def treeBill (w : β → Nat) (cs : List (Check β)) :=
  (cs.map (fun c => weight w c.rhs)).sum

def rootBill (w : β → Nat) (cs : List (Check β)) :=
  (cs.map (fun c => push w 0 c.target)).sum

def roots {α : Type} : (t : Chain α) → List (Wire t)
  | .out _ => []
  | .letE _ t => none :: (roots t).map some

def degree {α : Type} : (t : Chain α) → Wire t → Nat
  | .out _, i => nomatch i
  | .letE _ t, i => push (degree t) (fan t) i

theorem rootWeights (t : Chain α) (src : α → β) (tag : Wire t → β) (w : β → Nat) :
    rootBill w (demands t src tag) = ((roots t).map (fun i => w (tag i))).sum := by
  induction t with
  | out _ => rfl
  | letE a t ih =>
    simp only [demands,roots,rootBill,List.map_cons,List.sum_cons,List.map_map,push] at *
    rw [ih]; rfl

theorem treeWeights (t : Chain α) (src : α → β) (tag : Wire t → β) (w : β → Nat) :
    treeBill w (demands t src tag) = load t (fun i => w (src i)) +
      ((roots t).map (fun i => degree t i * w (tag i))).sum := by
  induction t with
  | out a => simp only [treeBill,demands,load,roots,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero,subWeight,weight]
  | letE a t ih =>
    have z : (fun i => w (push src (tag none) i)) = push (fun i => w (src i)) (w (tag none)) := by
      funext i; cases i <;> rfl
    have e := ih (push src (tag none)) (fun i => tag (some i))
    rw [z,split] at e
    simp only [treeBill,demands,roots,load,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,
      subWeight,weight,degree,push] at e ⊢
    omega

theorem costSum (t : Chain α) :
    ((roots t).map (fun i => degree t i - 1)).sum = surplus t ∧
    ((roots t).map (fun i => if degree t i = 1 then 1 else 0)).sum = cuts t := by
  induction t with
  | out _ => exact ⟨rfl,rfl⟩
  | letE a t ih =>
    simp only [roots,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,
      degree,push,surplus,cuts,ih.1]
    exact ⟨trivial,congrArg ((if fan t = 1 then 1 else 0) + ·) ih.2⟩

theorem boundDemands (t : Chain α) (K : Nat) (h : Packed K t)
    (src : α → β) (tag : Wire t → β) :
    ∀ c ∈ demands t src tag, area c.rhs < 2*K := by
  induction t with
  | out a =>
    intro c hc
    simp [demands] at hc
    subst c
    rw [renameArea]; exact h
  | letE a t ih =>
    intro c hc
    rw [demands,List.mem_cons] at hc
    rcases hc with eq | mem
    · subst c
      rw [renameArea]; exact h.1
    · exact ih h.2.2.2 _ _ _ mem

end Sparse.Pack
#print axioms Sparse.Pack.head
#print axioms Sparse.Pack.exactDemands
#print axioms Sparse.Pack.graph
#print axioms Sparse.Pack.acceptance
#print axioms Sparse.Pack.distinguish
#print axioms Sparse.Pack.rootWeights
#print axioms Sparse.Pack.treeWeights
#print axioms Sparse.Pack.costSum
#print axioms Sparse.Pack.boundDemands
