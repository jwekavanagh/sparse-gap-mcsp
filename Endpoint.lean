import Target

namespace Sparse.Stage
open Sparse.Cut Sparse.Elim Sparse.Affine Sparse.Neighborhood Sparse.Assembly
variable {n K M E P D e loss : Nat} {ι η α : Type} {can : ι → Prop}

def hidden (u : View ι η n can) (j : ι) := Sum.elim (fun _ => 0) (fun _ => 1) (u.label j)

def point (u : View ι η n can) (i : Fin n) (j : ι) :=
  Sum.elim (fun k => if k = i then 1 else 0) (fun _ => 0) (u.label j)

theorem counts (u : View ι η n can) (es : List (Expr ι)) :
    Split.L (relabel u es) = Cut.bill (hidden u) es ∧
    ∀ i, Split.occurrences (relabel u es) i = Cut.bill (point u i) es := by
  simp only [Split.L,Split.occurrences,Split.holes,relabel,Cut.bill,
    List.map_map,Function.comp_def,Pack.subWeight,weight]
  exact ⟨rfl,fun _ => rfl⟩

theorem transfer (u : View ι η n can) (es ts rs : List (Expr ι)) (tags : Tags u ts rs) :
    Cut.bill (hidden u) (es++ts) = Split.L (relabel u es ++ relabel u rs) + rs.length ∧
    ∀ i, Split.occurrences (relabel u es ++ relabel u rs) i =
      Cut.bill (point u i) (es++ts) := by
  have a : relabel u es ++ relabel u rs = relabel u (es++rs) := by simp [relabel]
  rw [a,(counts u _).1]
  constructor
  · have r := tagCost u ts rs tags (hidden u) 1 (fun i j h => by simp [hidden,h])
    simp only [Cut.bill,List.map_append,List.sum_append,Nat.mul_one] at r ⊢
    omega
  intro i
  rw [(counts u _).2]
  have r := tagCost u ts rs tags (point u i) 0 (fun k j h => by simp [point,h])
  simp only [Cut.bill,List.map_append,List.sum_append,Nat.mul_zero] at r ⊢
  omega

theorem limitedWidth (u : View ι η n can) (es ts rs : List (Expr ι)) (tags : Tags u ts rs)
    (width : ∀ t ∈ es++ts, (leaves t).length ≤ K) :
    Split.short (relabel u es ++ relabel u rs) K := by
  have short (t : Expr ι) (h : (leaves t).length ≤ K) :
      weight (Sum.elim (fun _ => 1) (fun _ => 0))
        (Pack.sub (fun j => Expr.lit (u.label j)) t) ≤ K := by
    rw [Pack.subWeight]
    rw [countLeaves] at h
    exact Nat.le_trans (Pack.weightMono t (fun i => by
      simp only [weight];cases u.label i <;> simp)) h
  rw [List.forall_mem_append] at width
  unfold Split.short relabel
  rw [List.forall_mem_append,List.forall_mem_map,List.forall_mem_map]
  refine ⟨fun t ht => short t (width.1 t ht),?_⟩
  have r := width.2
  clear width
  induction tags with
  | nil => simp
  | cons m _ ih =>
    obtain ⟨i,j,h,k⟩ := m
    rw [List.forall_mem_cons] at r ⊢
    refine ⟨short _ ?_,ih r.2⟩
    rw [countLeaves]
    have a := r.1
    rw [countLeaves,peelCost k] at a
    omega

theorem fewMisses (u : View ι η n can) (x : Vec n) (z : η → Bool) (ps : List ι)
    (es ts : List (Expr ι)) (l : List (ι → Bool))
    (h : Certified (state u x z) can ps (es++ts) l E) :
    Split.misses (relabel u es) x z ≤ E := by
  have a := errorBound _ _ _ _ _ _ h
  simp only [Split.misses,relabel,List.map_append,List.filter_append,List.length_append] at a ⊢
  omega

theorem endpoint {f : Law (Vec n)} {q : Law α} {raw : α → Vec n}
    (fair : Name.Fair f) (same : mass f = mass q) (pos : 0 < mass q)
    (law : Name.Close f q raw (radius K*K) e)
    (small : e * 2^(radius K*K+1) ≤ mass q)
    (u : View ι η n can) (es ts rs : List (Expr ι)) (tags : Tags u ts rs)
    (width : ∀ t ∈ es++ts, (leaves t).length ≤ K)
    (two : ∀ i, u.ord i = true → Cut.bill (point u i) (es++ts) ≤ 2)
    (v : α → Vec n) (z : α → η → Bool) (ps : α → List ι) (ed : α → List (Fin n))
    (proof : ∀ a, ∃ l : List (ι → Bool), l.length ≤ 2^M ∧
      Certified (state u (v a) (z a)) can (ps a) (es++ts) l E)
    (pins : ∀ a, (ps a).length ≤ P)
    (agree : ∀ a i, i ∉ ed a → v a i = raw a i)
    (inc : ∀ a i, i ∈ ed a → Cut.bill (point u i) (es++ts) ≤ D)
    (budget : (mass q*M + 2*(mass q*P) + D*q.M (fun a => (ed a).length)) *
      amplification K * K + mass q*P +
      2 * localError q ed (2*Cut.bill (hidden u) (es++ts)+es.length+rs.length) K D e ≤ mass q * loss)
    (failures : (mass q*E + q.M (fun a => (ed a).length)*D) * 2^(K+1) ≤ mass q * loss) :
    6*((List.finRange n).filter u.ord).length + 39*rs.length ≤
      27*Cut.bill (hidden u) (es++ts) + 24*Split.T (relabel u rs) + 6*M + 30*loss := by
  obtain ⟨r,c⟩ := transfer u es ts rs tags
  have cov (a) := taggedLimited u (v a) (z a) (ps a) es ts rs _
    (Classical.choose_spec (proof a)).2 (Classical.choose_spec (proof a)).1 tags
  have pin : q.M (fun a => (pinned u (ps a)).length) ≤ mass q*P := by
    rw [← constM]
    exact q.mono _ _ (fun a => Nat.le_trans (pinBound _ _) (pins a))
  have m : q.M (fun a => Split.misses (relabel u es) (v a) (z a)) ≤ mass q*E := by
    rw [← constM]
    exact q.mono _ _ (fun a => fewMisses _ _ _ _ _ _ _ (Classical.choose_spec (proof a)).2)
  have le : (2*Split.L (relabel u es ++ relabel u rs)+(relabel u es ++ relabel u rs).length) ≤
      2*Cut.bill (hidden u) (es++ts)+es.length+rs.length := by
    rw [r,List.length_append,show (relabel u es).length = es.length from List.length_map _,
      show (relabel u rs).length = rs.length from List.length_map _];omega
  have h := Split.residual (M:=M) (loss:=loss) (D:=D) fair same pos law small
    _ _ u.ord (limitedWidth u es ts rs tags width) (fun i hi => by rw [c];exact two i hi)
    v z (fun a => pinned u (ps a)) ed cov agree (fun a i hi => by rw [c];exact inc a i hi)
    (by
      apply Nat.le_trans _ budget
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right K
        (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
          (Nat.mul_le_mul_left 2 pin)) (Nat.le_refl _)))) pin)
        (Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.mul_le_mul_right _ le) (Nat.le_refl _))))
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add m (Nat.le_refl _))) failures)
  rw [show (relabel u rs).length = rs.length from List.length_map _] at h
  omega

end Sparse.Stage
#print axioms Sparse.Stage.counts
#print axioms Sparse.Stage.transfer
#print axioms Sparse.Stage.limitedWidth
#print axioms Sparse.Stage.fewMisses
#print axioms Sparse.Stage.endpoint
