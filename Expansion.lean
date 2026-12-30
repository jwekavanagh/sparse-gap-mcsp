import Reuse

namespace Sparse.Select
open Sparse.Stage Sparse.Elim Sparse.Pack Sparse.Cut Sparse.Affine Sparse.Cascade
open scoped Classical
variable {n w K H B R rounds passes m limit : Nat} {α : Type}
    {q : Law α} {raw : α → Vec n} {y : α → Fin w → Bool}
    {t : Chain (Source n w)} {val : α → Wire t → Bool}
    (z : Layout.Frame t q H B R K raw y val m rounds limit passes)

def fallback : Label t → Bool
  | .inl (.inr (.inr b)) => b
  | _ => false

noncomputable def plain (x : Vec n) := Stage.state (rate z).u x fallback

noncomputable def readList (i : Label t) :=
  if needed z i then Cut.leaves (formula z i) else [i]

noncomputable def coord (i : Label t) := (z.a.lookup i).getLeft?

noncomputable def supportOf (v : Write (Label t)) :=
  ((Cut.leaves v.item.2).flatMap (readList z)).filterMap (coord z)

noncomputable def fill (x : Vec n) (b : Bool) (i : Label t) :=
  if unknowns (rate z) i then b
  else if needed z i then ev (plain z x) (formula z i) else plain z x i

noncomputable def maskOf (v : Write (Label t)) (x : Vec n) : Name.Mask :=
  fun b => ev (fill z x b) v.item.2

theorem localMask (v : Write (Label t)) : Local (supportOf z v) (maskOf z v) := by
  intro x y h
  funext b
  apply frozen
  intro i hi
  have g : ∀ l ∈ readList z i, plain z x l = plain z y l := by
    intro l hl
    unfold plain Stage.state
    change Sum.elim _ _ (z.a.lookup l) = Sum.elim _ _ (z.a.lookup l)
    cases e : z.a.lookup l with
    | inr => rfl
    | inl j =>
      exact h j (List.mem_filterMap.mpr
        ⟨l,List.mem_flatMap.mpr ⟨i,hi,hl⟩,by simp [coord,e]⟩)
  by_cases u : needed z i
  · have eq : ev (plain z x) (formula z i) = ev (plain z y) (formula z i) :=
      frozen _ _ _ (by simpa [readList,u] using g)
    simp [fill,u,eq]
  have eq := g i (by simp [readList,u])
  simp [fill,u,eq]

theorem stableMask (v : Write (Label t)) (h : unpaid (rate z) v = []) (x : Vec n) (b : Bool) :
    maskOf z v x b = maskOf z v x false := by
  apply frozen
  intro i hi
  have k := List.filter_eq_nil_iff.mp h i hi
  simp [fill,k]

theorem sizeMask (packed : Packed K t) (v : Write (Label t)) (hv : v ∈ z.ws) :
    (supportOf z v).length ≤ (2*K+1)*(2*K+1) := by
  apply Nat.le_trans (List.length_filterMap_le _ _)
  have g := writeSize (K:=K) z.run (by rw [(indexValid t).1];exact packedArea t packed) v hv
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ g)
  apply Neighborhood.flat
  intro i _
  unfold readList
  split
  · exact widthFormula z packed i
  simp

theorem avoidRaw (v : Write (Label t)) (hv : v ∈ z.ws) (i : Fin n)
    (h : reads t i = 1) (u : z.a.site i = .inl (.inl i)) : i ∉ supportOf z v := by
  intro mem
  obtain ⟨l,b,k⟩ := List.mem_filterMap.mp mem
  have e : z.a.lookup l = .inl i := by cases g : z.a.lookup l <;> simp [coord,g] at k <;> simp [k]
  have a := z.a.inv e
  rw [u] at a
  subst l
  obtain ⟨j,g,p⟩ := List.mem_flatMap.mp b
  have q : first t (.inl (.inl i)) = true := by simp [first,h]
  by_cases m : needed z j
  · have cost := volumeFormula z (atom (.inl (.inl i)))
    have w := part _ j (fun l => if needed z l then weight (atom (.inl (.inl i))) (formula z l) else 0)
      ((labels t).all j)
    have y := Nat.le_trans w cost
    rw [ite_eq_left m] at y
    have inF : Sum.inl (Sum.inl i) ∈ Cut.leaves (formula z j) := by simpa [readList,m] using p
    have pos : 0 < weight (atom (.inl (.inl i))) (formula z j) := Extract.used _ _ inF
    obtain ⟨c,d⟩ := runAt z.run (.inl (.inl i))
    simp only [q,↓reduceIte] at c d
    have t := pay _ (atom (.inl (.inl i))) _ z.run.2.2.1
    change _ = bill _ _ at t
    omega
  have a : Sum.inl (Sum.inl i) = j := by simpa [readList,m] using p
  subst j
  have b := Extract.firstAvoid t v.item (by rw [← (original z.run).1]; exact List.mem_map_of_mem hv) _ g
  simp [q] at b

end Sparse.Select
#print axioms Sparse.Select.localMask
#print axioms Sparse.Select.stableMask
#print axioms Sparse.Select.sizeMask
#print axioms Sparse.Select.avoidRaw
