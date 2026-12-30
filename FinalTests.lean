import Classify

namespace Sparse.Stage
open Sparse.Cut Sparse.Elim Sparse.Affine Sparse.Neighborhood Sparse.Assembly
variable {n K M E P D e loss : Nat} {ι η α : Type} {can : ι → Prop}

theorem hiddenCount (u : View ι η n can) (s : List ι) :
    (s.filter (isHidden u)).length = (s.map (Stage.hidden u)).sum := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    cases h : u.label i <;>
      simp only [List.filter_cons,List.length_cons,List.map_cons,List.sum_cons,isHidden,
        Stage.hidden,h,Sum.isRight,Sum.elim,Bool.false_eq_true,↓reduceIte] at ih ⊢ <;> omega

theorem tagsSize (u : View ι η n can) (ts rs : List (Expr ι)) (h : Tags u ts rs) :
    ts.length = rs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons,ih]

theorem finalTests {f : Law (Vec n)} {q : Law α} {raw : α → Vec n}
    (fair : Name.Fair f) (same : mass f = mass q) (pos : 0 < mass q)
    (law : Name.Close f q raw (radius K*K) e)
    (small : e * 2^(radius K*K+1) ≤ mass q)
    (u : View ι η n can) (gs : List (Guard ι)) (valid : ∀ g ∈ gs, Valid id g)
    (width : ∀ t ∈ gs.map Mark.item, (leaves t).length ≤ K)
    (two : ∀ i, u.ord i = true → Cut.bill (Stage.point u i) (gs.map Mark.item) ≤ 2)
    (v : α → Vec n) (z : α → η → Bool) (ps : α → List ι) (ed : α → List (Fin n))
    (proof : ∀ a, ∃ l : List (ι → Bool), l.length ≤ 2^M ∧
      Certified (state u (v a) (z a)) can (ps a) (gs.map Mark.item) l E)
    (pins : ∀ a, (ps a).length ≤ P)
    (agree : ∀ a i, i ∉ ed a → v a i = raw a i)
    (inc : ∀ a i, i ∈ ed a → Cut.bill (Stage.point u i) (gs.map Mark.item) ≤ D)
    (budget : (mass q*M + 2*(mass q*P) + D*q.M (fun a => (ed a).length)) *
      amplification K * K + mass q*P +
      2 * localError q ed (2*Cut.bill (Stage.hidden u) (gs.map Mark.item)+gs.length) K D e ≤ mass q * loss)
    (failures : (mass q*E + q.M (fun a => (ed a).length)*D) * 2^(K+1) ≤ mass q * loss) :
    6*((List.finRange n).filter u.ord).length + 12*Stage.charge (Stage.hidden u) gs ≤
      27*consumers id (Stage.hidden u) gs + 24*(gs.filter (lone u)).length + 6*M + 30*loss := by
  obtain ⟨es,ts,rs,perm,tags,r,loneEq⟩ := classify u gs valid
  have eq (w : ι → Nat) : Cut.bill w (gs.map Mark.item) = Cut.bill w (es++ts) :=
    Groups.sumPerm (perm.map _)
  have len := perm.length_eq
  rw [List.length_map,List.length_append,tagsSize u ts rs tags] at len
  have b := endpoint (D:=D) (loss:=loss) fair same pos law small u es ts rs tags
    (fun t ht => width t (perm.mem_iff.mpr ht))
    (fun i hi => by rw [← eq];exact two i hi)
    v z ps ed (fun a => by
      obtain ⟨l,b,h⟩ := proof a
      exact ⟨l,b,certificatePerm h perm⟩) pins agree
    (fun a i hi => by rw [← eq];exact inc a i hi)
    (by rw [← eq,Nat.add_assoc _ es.length,← len];exact budget) failures
  rw [← eq,r,hiddenCount,loneEq] at b
  have g : consumers id (Stage.hidden u) gs + Stage.charge (Stage.hidden u) gs =
      Cut.bill (Stage.hidden u) (gs.map Mark.item) := pay _ _ _ valid
  change 6*_ + 39*Stage.charge (Stage.hidden u) gs ≤ _ at b
  omega

end Sparse.Stage
#print axioms Sparse.Stage.hiddenCount
#print axioms Sparse.Stage.tagsSize
#print axioms Sparse.Stage.finalTests
