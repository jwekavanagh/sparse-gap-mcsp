import Init

namespace Sparse.Prices

/-- After one round of eliminating private tops, c consumer leaves and k
target slots of a pinned wire survive. Eliminate once more if just one
occurrence survives. A target can pay for a tree, but never a branch. -/
def retained (c k : Nat) := if c+k ≤ 1 then 0 else 27*c + 12*k

/-- Gate-local charge. s=1 denotes an owner. Each unmarked occurrence
absent from the tests can fund a transfer of at most 40. A spent target
can transfer only 6. No assumption of any joins between tests. -/
theorem pinned (r u s c k : Nat) (many : 2 ≤ u) (uses : u ≤ r)
    (consumer : c ≤ u) (target : k+s ≤ 1) (notFree : 1 ≤ c+k) :
    26*s + 60*(r-u) + 40*(u-c) + 6*(1-s-k) + retained c k ≤ 80*(r-1) := by
  unfold retained
  split <;> omega

theorem eligible (r : Nat) (fan : 2 ≤ r) :
    26 + 60*(r-1) ≤ 80*(r-1)+6 ∧
    60*r ≤ 80*(r-1)+40 ∧
    60*(r-1) ≤ 80*(r-1) ∧
    80 ≤ 80*(r-1) ∧
    (3 ≤ r → 86 ≤ 80*(r-1)) := by omega

theorem high (r u : Nat) (fan : 9 ≤ r) (uses : u ≤ r) :
    60*(r-u+1)+26+12+40*u ≤ 80*(r-1) := by omega

theorem witness (r u : Nat) (fan : 2 ≤ r) (uses : u ≤ r) :
    60*(r-u)+26+40*u ≤ 80*r := by omega

/-- A single unknown can receive the supplement only when not discounted.
A prediction has at most one discounted occurrence. -/
theorem demand (ordinary discount supplement : Nat)
    (oneTop : discount ≤ 1)
    (covered : 2 ≤ ordinary + discount ∨ (1 ≤ ordinary ∧ 1 ≤ supplement)) :
    86 ≤ 60*ordinary + 26*discount + 26*supplement := by omega

/-- Clearing a common denominator for expected costs, L counts hidden
leaves, T counts hidden targets. Bounds may each lose e. -/
theorem forest (v i pieces f paid L T e : Nat)
    (support : v ≤ i+pieces+paid+e)
    (cost : 2*paid ≤ 2*f+L+e)
    (blind : i+f ≤ pieces+e)
    (split : pieces ≤ 2*L+T+e) :
    6*v ≤ 27*L+12*T+27*e := by omega

/-- X private raw inputs, D double reads, Q excess above two, S shared
excess and witness reads. P low-use names, V visible names, Y unselected.
The same error bound need not be tight for all five premises. -/
theorem total (m G D X P V Y Q S L T e : Nat)
    (slots : 2*m+S+Q ≤ G+X+e)
    (inputs : m ≤ X+D+Q+e)
    (partition : X ≤ P+V+Y+e)
    (prices : 27*L+12*T+86*Y+80*P+86*V ≤ 80*S+e)
    (low : 6*(D+P) ≤ 27*L+12*T+27*e) :
    83*m+37*Q ≤ 40*G+100*e := by omega

end Sparse.Prices
#print axioms Sparse.Prices.pinned
#print axioms Sparse.Prices.eligible
#print axioms Sparse.Prices.high
#print axioms Sparse.Prices.witness
#print axioms Sparse.Prices.demand
#print axioms Sparse.Prices.forest
#print axioms Sparse.Prices.total
