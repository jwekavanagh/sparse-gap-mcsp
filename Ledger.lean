import Cascade
import Prices

namespace Sparse.Cascade

/-- One entry for each source. Full and discounted slots are budgets for
occurrences in original predictions. A bonus covers one unpaired singleton.
A refund is supplied by a slot spent in an auxiliary prediction. -/
structure Entry where
  slots : Slots
  supply : Nat
  full : Nat
  discount : Nat
  bonus : Nat
  ordinary : Nat
  visible : Nat
  refund : Nat
  extra : Nat

def empty : Slots := ⟨0,0,0,0,0,0,0⟩

inductive Legal : Entry → Prop where
  | silent : Legal ⟨empty,0,0,0,0,0,0,0,0⟩
  | known (a : Slots) (r s : Nat) (fan : 2 ≤ r) (owner : s + roots a = 1)
      (out : uses a ≤ r) (lone : a.lone ≤ a.targets) (done : settled a) :
      Legal ⟨a,r-1,0,0,0,0,0,0,0⟩
  | unknown (a : Slots) (r s : Nat) (fan : 2 ≤ r) (owner : s + roots a = 1)
      (out : uses a ≤ r) (done : settled a) (unresolved : a.lone = 0) :
      Legal ⟨a,r-1,r-uses a,s,0,0,0,6*a.privateUse+40*a.privateTarget,0⟩
  | exception (a : Slots) (r s : Nat) (fan : 2 ≤ r) (owner : s + roots a = 1)
      (out : uses a ≤ r) (lone : a.lone ≤ a.targets) :
      Legal ⟨a,r-1,r-uses a,s,0,0,0,0,66⟩
  | large (a : Slots) (r s : Nat) (fan : 9 ≤ r) (owner : s + roots a = 1)
      (out : uses a ≤ r) (lone : a.lone ≤ a.targets) :
      Legal ⟨a,r-1,r-uses a+s,0,1,0,0,0,0⟩
  | witness (a : Slots) (r : Nat) (fan : 2 ≤ r) (owner : roots a = 0)
      (out : uses a ≤ r) (lone : a.lone ≤ a.targets) :
      Legal ⟨a,r,r-uses a,0,1,0,0,0,0⟩
  | single (a : Slots) (owner : roots a = 0) (out : uses a ≤ 1)
      (lone : a.lone ≤ a.targets) : Legal ⟨a,1,0,0,0,0,0,0,0⟩
  | cut (a : Slots) (owner : roots a ≤ 1) (out : uses a ≤ 1)
      (lone : a.lone ≤ a.targets) : Legal ⟨a,0,0,0,0,0,0,0,52⟩
  | low (r : Nat) (fan : 2 ≤ r) : Legal ⟨empty,r-1,0,0,0,1,0,0,0⟩
  | high (r : Nat) (fan : 3 ≤ r) : Legal ⟨empty,r-1,0,0,0,0,1,0,0⟩

def paid (a : Entry) :=
  60*a.full+26*a.discount+26*a.bonus+80*a.ordinary+86*a.visible+due a.slots

def allowed (a : Entry) := 80*a.supply+rebate a.slots+a.refund+a.extra

theorem balance (a : Entry) (h : Legal a) : paid a ≤ allowed a := by
  cases h with
  | known a r s f o u l d =>
    simpa [paid,allowed] using paidKnown a r s f o u l d
  | unknown a r s f o u d v =>
    simpa [paid,allowed,Nat.add_assoc] using paidUnknown a r s f o u d v
  | exception a r s f o u l =>
    simpa [paid,allowed] using paidException a r s f o u l
  | large a r s f o u l =>
    simpa [paid,allowed] using paidLarge a r s f o u l
  | witness a r f o u l =>
    have k := paidWitness a r f o u l
    simp only [paid,allowed]
    omega
  | single | cut =>
    simp only [paid,allowed,due,rebate,uses,roots] at *
    omega
  | low | high | silent =>
    simp only [paid,allowed,due,rebate,empty]
    omega

def sum {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum
def leaves (a : Entry) := a.slots.leaves
def targets (a : Entry) := a.slots.targets
def lone (a : Entry) := a.slots.lone
def spent (a : Entry) := 40*a.slots.spent + 6*a.slots.spentTarget

theorem collect (xs : List Entry) (good : ∀ a ∈ xs, Legal a) :
    60*sum xs Entry.full + 26*sum xs Entry.discount + 26*sum xs Entry.bonus +
      80*sum xs Entry.ordinary + 86*sum xs Entry.visible + sum xs spent +
      27*sum xs leaves + 24*sum xs lone ≤
    80*sum xs Entry.supply + 12*sum xs targets + sum xs Entry.refund + sum xs Entry.extra := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.forall_mem_cons] at good
    have k := balance x good.1
    specialize ih good.2
    simp only [sum,List.map_cons,List.sum_cons,paid,allowed,due,rebate,spent,leaves,lone,targets]
      at k ih ⊢
    omega

structure Prediction where
  full : Nat
  discount : Nat
  bonus : Nat

def covered (a : Prediction) :=
  a.discount ≤ 1 ∧ (2 ≤ a.full+a.discount ∨ (1 ≤ a.full ∧ 1 ≤ a.bonus))

theorem need (ys : List Prediction) (h : ∀ y ∈ ys, covered y) :
    86*ys.length ≤ 60*sum ys Prediction.full + 26*sum ys Prediction.discount +
      26*sum ys Prediction.bonus := by
  induction ys with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    rw [List.forall_mem_cons] at h
    have k := Prices.demand _ _ _ h.1.1 h.1.2
    specialize ih h.2
    simp only [sum,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem audit (xs : List Entry) (ys : List Prediction)
    (good : ∀ a ∈ xs, Legal a) (h : ∀ y ∈ ys, covered y)
    (full : sum ys Prediction.full ≤ sum xs Entry.full)
    (discount : sum ys Prediction.discount ≤ sum xs Entry.discount)
    (bonus : sum ys Prediction.bonus ≤ sum xs Entry.bonus)
    (transfer : sum xs Entry.refund ≤ sum xs spent)
    (m G D X Q err : Nat)
    (slots : 2*m+sum xs Entry.supply+Q ≤ G+X+err)
    (inputs : m ≤ X+D+Q+err)
    (partition : X ≤ sum xs Entry.ordinary+sum xs Entry.visible+ys.length+err)
    (low : 6*(D+sum xs Entry.ordinary)+12*sum xs targets ≤
      27*sum xs leaves+24*sum xs lone+30*err) :
    83*m+37*Q ≤ 40*G+101*err+sum xs Entry.extra := by
  have := collect xs good
  have := need ys h
  omega

end Sparse.Cascade
#print axioms Sparse.Cascade.balance
#print axioms Sparse.Cascade.collect
#print axioms Sparse.Cascade.need
#print axioms Sparse.Cascade.audit
