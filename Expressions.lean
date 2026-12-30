import Registry

namespace Sparse.Split
open Sparse.Fold Sparse.Assembly Sparse.Elim Sparse.Affine Sparse.Neighborhood
variable {n K D M e loss : Nat} {η α : Type}

def Limited (es : Tests n η) (ord : Fin n → Bool) (x : Vec n) (z : η → Bool)
    (pins : List (Fin n)) (M : Nat) :=
  ∃ l : List (Vec n), l.length ≤ 2^M ∧ ∀ y : Vec n,
    (∀ i, ord i = false ∨ i ∈ pins → y i = x i) →
    (∀ t ∈ es, ev (Sum.elim y z) t = ev (Sum.elim x z) t) → y ∈ l

theorem exactSize (es : Tests n η) :
    (register es).length + es.length = 2*L es + 2*T es := by
  unfold register L T
  induction es with
  | nil => rfl
  | cons e es ih =>
    have tight : (listing (split e)).length + 1 =
        2*holes e + (if holes e = 0 then 2 else 0) := by
      obtain ⟨v,t⟩ := statistics e
      unfold Tight at t
      rw [v] at t
      cases h : split e with
      | plain u =>
        rw [h] at t
        simp [listing,ordinaryOnly,bit] at t
        simp [listing]; split <;> omega
      | bottom | top =>
        rw [h] at t
        simp only [ordinaryOnly,bit,Bool.false_eq_true,↓reduceIte] at t
        split <;> omega
    by_cases h : holes e = 0 <;> simp only [List.flatMap_cons,List.length_append,
      List.filter_cons,List.map_cons,List.sum_cons,decide_eq_true_eq,h,↓reduceIte,
      List.length_cons] at tight ⊢ <;> omega

/-- A read-twice system of Boolean expressions. Hidden leaves may be arbitrary
functions of the sample. Tests with no hidden leaf cost one target each. -/
theorem pieceEstimate {f : Law (Vec n)} {q : Law α} {raw : α → Vec n}
    (fair : Name.Fair f) (same : mass f = mass q) (pos : 0 < mass q)
    (law : Name.Close f q raw (radius K*K) e)
    (small : e * 2^(radius K*K+1) ≤ mass q)
    (es : Tests n η) (ord : Fin n → Bool) (width : short es K)
    (two : ∀ i, ord i = true → occurrences es i ≤ 2)
    (v : α → Vec n) (z : α → η → Bool) (pins ed : α → List (Fin n))
    (bound : ∀ a, Limited es ord (v a) (z a) (pins a) M)
    (agree : ∀ a i, i ∉ ed a → v a i = raw a i)
    (inc : ∀ a i, i ∈ ed a → occurrences es i ≤ D)
    (budget : errorBudget q pins ed M D K + q.M (fun a => (pins a).length) +
      2 * localError q ed (2*L es+T es) K D e ≤ mass q * loss) :
    6*((List.finRange n).filter ord).length ≤ 3*L es+12*(register es).length+6*M+18*loss := by
  let a := catalog es ord width two
  let data := (register es).get
  obtain ⟨ts,perm,links,recover,res⟩ := trees a data (fun _ => rfl) es _ (indexed _)
  have size := Split.size es
  have cv (u) : Cover (board a) ts (v u) (input data (v u) (z u)) (pins u) M := by
    obtain ⟨l,t,h⟩ := bound u
    exact ⟨l,t,fun y fix eq => h y fix (recover (v u) (z u) y eq)⟩
  have b : localError q ed (register es).length K D e ≤
      localError q ed (2*L es+T es) K D e :=
    Nat.add_le_add (Nat.mul_le_mul_right _ size) (Nat.le_refl _)
  refine readTwiceTrees (M:=M) (D:=D) (L:=L es) (T:=(register es).length) (loss:=loss)
    fair same pos law small (design a) ts (List.Perm.of_eq perm) v
    (fun u => input data (v u) (z u)) pins ed cv (fun u => links (v u) (z u)) agree
    (fun u i hi => Nat.le_trans (visits es ord width two i) (inc u i hi))
    (fun u => res (v u)) (by omega) (by omega) ?_
  rw [Nat.mul_add (mass q) _ loss]
  omega

theorem expressions {f : Law (Vec n)} {q : Law α} {raw : α → Vec n}
    (fair : Name.Fair f) (same : mass f = mass q) (pos : 0 < mass q)
    (law : Name.Close f q raw (radius K*K) e)
    (small : e * 2^(radius K*K+1) ≤ mass q)
    (es : Tests n η) (ord : Fin n → Bool) (width : short es K)
    (two : ∀ i, ord i = true → occurrences es i ≤ 2)
    (v : α → Vec n) (z : α → η → Bool) (pins ed : α → List (Fin n))
    (bound : ∀ a, Limited es ord (v a) (z a) (pins a) M)
    (agree : ∀ a i, i ∉ ed a → v a i = raw a i)
    (inc : ∀ a i, i ∈ ed a → occurrences es i ≤ D)
    (budget : errorBudget q pins ed M D K + q.M (fun a => (pins a).length) +
      2 * localError q ed (2*L es+T es) K D e ≤ mass q * loss) :
    6*((List.finRange n).filter ord).length + 12*es.length ≤ 27*L es+24*T es+6*M+18*loss := by
  have h := pieceEstimate (loss:=loss) (D:=D) fair same pos law small es ord width two
    v z pins ed bound agree inc budget
  have := exactSize es
  omega

end Sparse.Split
#print axioms Sparse.Split.exactSize
#print axioms Sparse.Split.pieceEstimate
#print axioms Sparse.Split.expressions
