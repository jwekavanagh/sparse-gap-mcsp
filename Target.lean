import Projection

namespace Sparse.Stage
open Sparse.Cut Sparse.Elim Sparse.Affine
variable {n : Nat} {ι η : Type} {can : ι → Prop}

/-- Follow the target through negations and XOR sides.
The cheaper expression has the target occurrence set to zero. -/
inductive Peel (i : ι) : Expr ι → Expr ι → Prop
  | here : Peel i (.lit i) (.con false)
  | neg {a r} : Peel i a r → Peel i (.inv a) (.inv r)
  | left {a r} (b : Expr ι) : Peel i a r → Peel i (.xor a b) (.xor r b)
  | right {a r} (b : Expr ι) : Peel i a r → Peel i (.xor b a) (.xor b r)

theorem peelEval {i : ι} {t r : Expr ι} (h : Peel i t r) (x : ι → Bool) :
    ev x t = (ev x r ^^ x i) := by
  induction h with
  | here => simp [ev]
  | neg h ih => simp only [ev,ih];exact (by decide : ∀ a b, (!(a ^^ b)) = ((!a) ^^ b)) _ _
  | left b h ih =>
    simp only [ev,ih]
    exact (by decide : ∀ a b c, ((a ^^ b) ^^ c) = ((a ^^ c) ^^ b)) _ _ _
  | right b h ih =>
    simp only [ev,ih]
    exact (by decide : ∀ a b c, (a ^^ (b ^^ c)) = ((a ^^ b) ^^ c)) _ _ _

theorem peelCost {i : ι} {t r : Expr ι} (h : Peel i t r) (w : ι → Nat) :
    weight w t = weight w r + w i := by
  induction h <;> simp_all only [weight] <;> omega

inductive Tags (u : View ι η n can) : List (Expr ι) → List (Expr ι) → Prop
  | nil : Tags u [] []
  | cons {t r ts rs} : (∃ i j, u.label i = .inr j ∧ Peel i t r) →
      Tags u ts rs → Tags u (t::ts) (r::rs)

theorem tagCost (u : View ι η n can) (ts rs : List (Expr ι))
    (h : Tags u ts rs) (w : ι → Nat) (v : Nat)
    (fixed : ∀ i j, u.label i = .inr j → w i = v) :
    Cut.bill w ts = Cut.bill w rs + rs.length*v := by
  unfold Cut.bill
  induction h with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨i,j,e,p⟩ := h
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,peelCost p,fixed i j e,
      List.length_cons,Nat.succ_mul,ih]
    omega

theorem tagKeep (u : View ι η n can) (ts rs : List (Expr ι))
    (h : Tags u ts rs) (x y : Vec n) (z : η → Bool)
    (eq : ∀ r ∈ rs, ev (state u y z) r = ev (state u x z) r) :
    ∀ t ∈ ts, ev (state u y z) t = ev (state u x z) t := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨i,j,e,p⟩ := h
    rw [List.forall_mem_cons] at eq ⊢
    refine ⟨?_,ih eq.2⟩
    rw [peelEval p,peelEval p,eq.1]
    simp [state,e]

theorem named {u : View ι η n can} {x y : Vec n} {z : η → Bool} {ts : List (Expr ι)} :
    (∀ t ∈ relabel u ts, ev (Sum.elim y z) t = ev (Sum.elim x z) t) ↔
      ∀ t ∈ ts, ev (state u y z) t = ev (state u x z) t := by
  simp only [relabel,List.forall_mem_map,Pack.subEv,ev];rfl

theorem taggedLimited {M E : Nat} (u : View ι η n can) (x : Vec n) (z : η → Bool) (ps : List ι)
    (es ts rs : List (Expr ι)) (l : List (ι → Bool))
    (h : Certified (state u x z) can ps (es++ts) l E) (small : l.length ≤ 2^M)
    (tags : Tags u ts rs) :
    Split.Limited (relabel u es ++ relabel u rs) u.ord x z (pinned u ps) M := by
  obtain ⟨a,b,c⟩ := limited u x z ps _ l h small
  refine ⟨a,b,fun y fix eq => c y fix (named.mpr ?_)⟩
  rw [List.forall_mem_append] at eq ⊢
  exact ⟨named.mp eq.1,tagKeep u ts rs tags x y z (named.mp eq.2)⟩

end Sparse.Stage
#print axioms Sparse.Stage.peelEval
#print axioms Sparse.Stage.peelCost
#print axioms Sparse.Stage.tagCost
#print axioms Sparse.Stage.tagKeep
#print axioms Sparse.Stage.named
#print axioms Sparse.Stage.taggedLimited
