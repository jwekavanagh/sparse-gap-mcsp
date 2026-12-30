import Init

namespace Sparse.Cascade

/-- The test occurrences of one hidden wire. A spent occurrence is routed to
an auxiliary prediction. A private occurrence is the variable being solved
for. The remaining occurrences occur in final tests. -/
structure Slots where
  spent : Nat
  spentTarget : Nat
  privateUse : Nat
  privateTarget : Nat
  leaves : Nat
  targets : Nat
  lone : Nat

def uses (a : Slots) := a.spent + a.privateUse + a.leaves
def roots (a : Slots) := a.spentTarget + a.privateTarget + a.targets
def due (a : Slots) := 40*a.spent + 6*a.spentTarget + 27*a.leaves + 24*a.lone
def rebate (a : Slots) := 12*a.targets

/-- Every excluded singleton or free gate may be paid for with a
constant loss. The bound is independent of the number of passes. -/
def settled (a : Slots) :=
  (a.privateUse+a.privateTarget = 1 ∧ a.leaves+a.targets = 0) ∨
  (a.privateUse+a.privateTarget = 0 ∧ 2 ≤ a.leaves+a.targets)

theorem paidUnknown (a : Slots) (r s : Nat) (fan : 2 ≤ r)
    (owner : s + roots a = 1) (out : uses a ≤ r)
    (done : settled a) (unknown : a.lone = 0) :
    60*(r-uses a)+26*s+due a ≤
      80*(r-1)+rebate a+6*a.privateUse+40*a.privateTarget := by
  unfold settled at done
  unfold uses at *
  unfold roots at owner
  unfold due rebate
  rcases done with h|h <;> omega

theorem paidKnown (a : Slots) (r s : Nat) (fan : 2 ≤ r)
    (owner : s + roots a = 1) (out : uses a ≤ r) (lone : a.lone ≤ a.targets) :
    settled a → due a ≤ 80*(r-1)+rebate a := by
  intro done
  unfold settled at done
  unfold due rebate
  unfold roots at owner
  unfold uses at out
  omega

theorem paidLarge (a : Slots) (r s : Nat) (fan : 9 ≤ r)
    (owner : s + roots a = 1) (out : uses a ≤ r) (lone : a.lone ≤ a.targets) :
    60*(r-uses a+s)+26+due a ≤ 80*(r-1)+rebate a := by
  unfold due rebate
  unfold roots at owner
  unfold uses at *
  omega

theorem paidWitness (a : Slots) (r : Nat) (fan : 2 ≤ r)
    (owner : roots a = 0) (out : uses a ≤ r) (lone : a.lone ≤ a.targets) :
    60*(r-uses a)+26+due a ≤ 80*r := by
  unfold due
  unfold roots at owner
  unfold uses at *
  omega

theorem paidException (a : Slots) (r s : Nat) (fan : 2 ≤ r)
    (owner : s + roots a = 1) (out : uses a ≤ r) (lone : a.lone ≤ a.targets) :
    60*(r-uses a)+26*s+due a ≤ 80*(r-1)+rebate a+66 := by
  unfold due rebate
  unfold roots at owner
  unfold uses at *
  omega

end Sparse.Cascade
#print axioms Sparse.Cascade.paidUnknown
#print axioms Sparse.Cascade.paidKnown
#print axioms Sparse.Cascade.paidLarge
#print axioms Sparse.Cascade.paidWitness
#print axioms Sparse.Cascade.paidException
