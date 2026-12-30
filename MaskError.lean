import Reading

namespace Sparse.Select
open Sparse.Stage Sparse.Elim Sparse.Pack Sparse.Cut Sparse.Affine Sparse.Cascade
open scoped Classical
variable {n w K H B R rounds passes m limit : Nat} {α : Type}
    {q : Law α} {raw : α → Vec n} {y : α → Fin w → Bool}
    {t : Chain (Source n w)} {val : α → Wire t → Bool}
    (z : Layout.Frame t q H B R K raw y val m rounds limit passes)
variable (a : Allocation z) (d : Fin n)

theorem atMostOne (v : Write (Label t)) (h : v ∈ pending z a) :
    (unpaid (rate z) v).length ≤ 1 := by
  rcases List.mem_append.mp h with k|k
  · obtain ⟨_,e,_⟩ := a.promotes v k
    simp [e]
  obtain ⟨b,hb,r⟩ := List.mem_flatten.mp k
  rcases a.conflicts b hb with ⟨w,rfl,e⟩|⟨w,u,j,rfl,e,f⟩
  · simp at r
    simp [r,e]
  simp at r
  rcases r with rfl|rfl
  · simp [e]
  simp [f]

theorem actualArg (v : Write (Label t)) (h : v ∈ pending z a) (i : Label t)
    (hi : i ∈ Cut.leaves v.item.2) (u : unknowns (rate z) i = true) :
    arg z v = i ∧ Witness.onceW t i = false := by
  have b := atMostOne z a v h
  have k : i ∈ unpaid (rate z) v := List.mem_filter.mpr ⟨hi,u⟩
  constructor
  · unfold arg
    generalize unpaid (rate z) v = l at *
    cases l with
    | nil => contradiction
    | cons j l =>
      cases l with
      | nil => simp at k; exact k.symm
      | cons => simp at b
  rcases i with (j|(j|c))|j <;> try rfl
  have e := of_decide_eq_true u
  simp [regular,reducedPrice,incomeWitness] at e
  simp [Witness.onceW,show Extract.wk t j ≠ 1 by omega]

noncomputable def penalty (x : α) (i : Label t) :=
  let v := sample t raw y val x
  bit (v i ^^ ev v (formula z i))

theorem filledLeaf (packed : Packed K t) (x : α) (v : Write (Label t))
    (h : v ∈ pending z a) (i : Label t) (hi : i ∈ Cut.leaves v.item.2)
    (good : reserveFee z (penalty z x) i = 0) :
    fill z (Layout.vector z.a raw y val x) (sample t raw y val x (arg z v)) i =
      Single.clearOnce (sample t raw y val x) (Witness.onceW t) i := by
  cases u : unknowns (rate z) i with
  | true =>
    obtain ⟨b,c⟩ := actualArg z a v h i hi u
    simp [fill,u,b,Single.clearOnce,c]
  | false =>
    by_cases b : needed z i
    · have c : Witness.onceW t i = false := by
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp b.1
        rfl
      have g := weightAgree (formula z i) _ _ _ (supplied z i b).2 (plainShown z x)
      simp only [fill,u,b,↓reduceIte,Bool.false_eq_true,Single.clearOnce,c,g]
      rw [reserveFee,ite_eq_left b] at good
      unfold penalty at good
      dsimp only at good
      cases e : sample t raw y val x i <;> cases f : ev (sample t raw y val x) (formula z i) <;>
        simp [bit,e,f] at good ⊢
    obtain ⟨m,s⟩ := relevant z a v h
    simp [fill,u,b,direct z packed x v m s i hi u b]

theorem oneError (packed : Packed K t) (x : α) (v : Write (Label t)) (h : v ∈ pending z a) :
    mismatch z d (maskOf z) x v ≤
      bit (Single.differs (sample t raw y val x) (Witness.onceW t) v.item) +
      weight (reserveFee z (penalty z x)) v.item.2 := by
  by_cases b : weight (reserveFee z (penalty z x)) v.item.2 = 0
  · have eq : maskOf z v (Layout.vector z.a raw y val x) (sample t raw y val x (arg z v)) =
        ev (Single.clearOnce (sample t raw y val x) (Witness.onceW t)) v.item.2 := by
      apply frozen
      intro i hi
      apply filledLeaf z a packed x v h i hi
      have k := part _ i (reserveFee z (penalty z x)) hi
      rw [Extract.leafWeight,b] at k
      exact Nat.eq_zero_of_le_zero k
    have u := rawTarget z a d v h
    have r : Layout.vector z.a raw y val x (dst d v) = sample t raw y val x v.item.1 := by
      change sample t raw y val x (z.a.site (dst d v)) = sample t raw y val x (owner v)
      rw [u.2.2.2,u.1]; rfl
    change bit (Layout.vector z.a raw y val x (dst d v) ^^
      maskOf z v (Layout.vector z.a raw y val x) (sample t raw y val x (arg z v))) ≤ _
    rw [r,eq,b,Single.differs]
    cases sample t raw y val x v.item.1 <;>
      cases ev (Single.clearOnce (sample t raw y val x) (Witness.onceW t)) v.item.2 <;> decide
  have k : mismatch z d (maskOf z) x v ≤ 1 := by unfold mismatch;dsimp only;unfold bit;split <;> decide
  omega

end Sparse.Select
#print axioms Sparse.Select.atMostOne
#print axioms Sparse.Select.actualArg
#print axioms Sparse.Select.filledLeaf
#print axioms Sparse.Select.oneError
