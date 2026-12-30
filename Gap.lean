import Bank
import Fiber

namespace Sparse.Inner
open Sparse.Pack Sparse.Cut Sparse.Elim
variable {n m w g s L h : Nat}

/-- Coordinates may be ordered by any bijection. -/
structure Index (m n : Nat) where
  addr : Fin m → Word n
  slot : Word n → Fin m
  left : ∀ i, slot (addr i) = i
  right : ∀ u, addr (slot u) = u

def encode (a : Index m n) (t : Table n) (i : Fin m) := t (a.addr i)
def decode (a : Index m n) (x : Fin m → Bool) (u : Word n) := x (a.slot u)

theorem table (a : Index m n) (t : Table n) : decode a (encode a t) = t := by
  funext u; simp [decode,encode,a.right]

theorem word (a : Index m n) (x : Fin m → Bool) : encode a (decode a x) = x := by
  funext i; simp [decode,encode,a.left]

/-- YES through L inclusive. NO from s+1 inclusive. -/
structure Gap (a : Index m n) (L s : Nat) (f : (Source m w → Bool) → Bool) : Prop where
  ordered : L ≤ s
  yes : ∀ t, Small L t → Accept f (encode a t)
  no : ∀ t, ¬Small s t → ¬Accept f (encode a t)

variable {a : Index m n} {f : (Source m w → Bool) → Bool}

theorem nonemptyGap (h : Gap a L s f) : Accept f (fun _ => false) := by
  exact h.yes (fun _ => false) ⟨0,Nat.zero_le _,_,.out (.inr false),fun _ => rfl⟩

def words (a : Index m n) (s : Nat) := (catalog n s).map (encode a)

theorem cover (v : Gap a L s f) (x) (hx : Accept f x) : x ∈ words a s := by
  have z : Small s (decode a x) := by
    apply Classical.byContradiction
    intro k
    exact v.no _ k (by rw [word]; exact hx)
  exact List.mem_map.mpr ⟨_,(exactCatalog _ _ _).mpr z,word a x⟩

theorem smallWords (a : Index m n) (room : n+s+2 ≤ 2^h) :
    (words a s).length ≤ 2^bits s h := by
  rw [words,List.length_map]; exact logSize n s h room

theorem gapLower (c : Circuit _ g f) (v : Gap a L s f) (room : n+s+2 ≤ 2^h) :
    m ≤ g+1+bits s h :=
  lower c (nonemptyGap v) (words a s) (cover v) (smallWords a room)

def Controlled (t : Chain (Source m w)) (K M : Nat) :=
  ∀ x z b, Solves t (feed x z) b →
    (pins (first t) (env t x z b) (forest t)).length ≤ M * (2*K+1) ∧
    ok (env t x z b) (reduced (first t) (retain (first t) (env t x z b) (forest t))) ∧
    follows (env t x z b) (env t x z b)
      (predictions (first t) (retain (first t) (env t x z b) (forest t)))

theorem gapForest (c : Circuit _ g f) (v : Gap a L s f) (room : n+s+2 ≤ 2^h)
    (K : Nat) (pos : 0 < K) :
    ∃ t : Chain (Source m w), eval t = f ∧ Packed K t ∧ size t ≤ g ∧ cuts t*K ≤ g ∧
      m ≤ (once t).length + (twice t).length + excess t + bits s h ∧
      2*m + supply t + excess t ≤ g + (once t).length + 2*bits s h + 1 ∧
      Controlled t K (bits s h) := by
  have b := smallWords a room
  obtain ⟨t,e,p,j,k,u,y⟩ := firstForest c _ (nonemptyGap v) _ _ (cover v) b K pos
  refine ⟨t,e,p,j,k,u,y,?_⟩
  subst f
  exact fun x z w hw => firstLoss t p x z w hw _ (cover v) b

end Sparse.Inner
#print axioms Sparse.Inner.table
#print axioms Sparse.Inner.word
#print axioms Sparse.Inner.nonemptyGap
#print axioms Sparse.Inner.cover
#print axioms Sparse.Inner.smallWords
#print axioms Sparse.Inner.gapLower
#print axioms Sparse.Inner.gapForest
