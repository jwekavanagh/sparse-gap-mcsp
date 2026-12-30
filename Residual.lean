import NoHidden

namespace Sparse.Split
open Sparse.Elim Sparse.Affine Sparse.Assembly Sparse.Neighborhood
variable {n K D M e loss : Nat} {η α : Type}

theorem freeCount {p : Law (Vec n)} {q : Law α} {raw : α → Vec n}
    (fair : Name.Fair p) (same : mass p = mass q) (law : Name.Close p q raw (radius K*K) e)
    (small : e * 2^(radius K*K+1) ≤ mass q) (es : Tests n η) (width : short es K)
    (v : α → Vec n) (z : α → η → Bool) (ed : α → List (Fin n))
    (agree : ∀ a i, i ∉ ed a → v a i = raw a i)
    (inc : ∀ a i, i ∈ ed a → occurrences es i ≤ D) :
    mass q*T (active es) ≤
      (q.M (fun a => misses es (v a) (z a)) + q.M (fun a => (ed a).length)*D) * 2^(K+1) := by
  have scale : K+1 ≤ radius K*K+1 := by unfold radius;rw [Nat.succ_mul];omega
  have u := lower fair same (shorten law)
    (Nat.le_trans (Nat.mul_le_mul_left e (Nat.pow_le_pow_right (by decide) scale)) small)
    es width z
  have h := q.mono (fun a => misses es (raw a) (z a))
    (fun a => misses es (v a) (z a) + (ed a).length * D)
    (fun a => edited es _ _ _ _ (agree a) (inc a))
  rw [q.add,q.scale] at h
  exact Nat.le_trans u (Nat.mul_le_mul_right _ h)

theorem costSub (f : α → Nat) (s t : List α) (sub : s.Sublist t) :
    (s.map f).sum ≤ (t.map f).sum := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons i _ ih => rw [List.map_cons,List.sum_cons];omega
  | cons_cons i _ ih => exact Nat.add_le_add (Nat.le_refl _) ih

theorem thin (es tags : Tests n η) (ord : Fin n → Bool) (x : Vec n) (z : η → Bool)
    (pins : List (Fin n)) (h : Limited (es++tags) ord x z pins M) :
    Limited (active es++tags) ord x z pins M := by
  classical
  obtain ⟨l,k,u⟩ := h
  refine ⟨l,k,fun y fix eq => u y fix ?_⟩
  intro t ht
  rcases List.mem_append.mp ht with a|b
  · by_cases p : retain t = true
    · exact eq t (List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨a,p⟩)))
    have yes (v : Vec n) : ev (Sum.elim v z) t = true := by
      cases w : ev (Sum.elim v z) t with
      | true => rfl
      | false => exact False.elim (p (decide_eq_true ⟨v,z,w⟩))
    rw [yes,yes]
  exact eq t (List.mem_append.mpr (.inr b))

/-- Free tests are intended to be true except for the accounted failures.
Tagged tests preserve their value, which may be an arbitrary hidden target. -/
theorem residual {f : Law (Vec n)} {q : Law α} {raw : α → Vec n}
    (fair : Name.Fair f) (same : mass f = mass q) (pos : 0 < mass q)
    (law : Name.Close f q raw (radius K*K) e)
    (small : e * 2^(radius K*K+1) ≤ mass q)
    (es tags : Tests n η) (ord : Fin n → Bool) (width : short (es++tags) K)
    (two : ∀ i, ord i = true → occurrences (es++tags) i ≤ 2)
    (v : α → Vec n) (z : α → η → Bool) (pins ed : α → List (Fin n))
    (bound : ∀ a, Limited (es++tags) ord (v a) (z a) (pins a) M)
    (agree : ∀ a i, i ∉ ed a → v a i = raw a i)
    (inc : ∀ a i, i ∈ ed a → occurrences (es++tags) i ≤ D)
    (budget : errorBudget q pins ed M D K + q.M (fun a => (pins a).length) +
      2 * localError q ed (2*L (es++tags)+(es++tags).length) K D e ≤ mass q * loss)
    (failures : (q.M (fun a => misses es (v a) (z a)) + q.M (fun a => (ed a).length)*D) *
      2^(K+1) ≤ mass q * loss) :
    6*((List.finRange n).filter ord).length + 12*tags.length ≤ 27*L (es++tags)+24*T tags+6*M+30*loss := by
  have sub : (active es++tags).Sublist (es++tags) :=
    (List.filter_sublist).append (List.Sublist.refl _)
  have o (i) : occurrences (active es++tags) i ≤ occurrences (es++tags) i :=
    costSub (spike i) _ _ sub
  have lc : L (active es++tags) ≤ L (es++tags) := costSub holes _ _ sub
  have tc : T (active es++tags) ≤ (es++tags).length :=
    Nat.le_trans (List.length_filter_le _ _) sub.length_le
  have le : localError q ed (2*L (active es++tags)+T (active es++tags)) K D e ≤
      localError q ed (2*L (es++tags)+(es++tags).length) K D e :=
    Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.le_refl _)
  have h := expressions (loss:=loss) (D:=D) fair same pos law small (active es++tags) ord
    (fun t ht => width t (sub.subset ht)) (fun i hi => Nat.le_trans (o i) (two i hi))
    v z pins ed (fun a => thin es tags ord _ _ _ (bound a)) agree
    (fun a i hi => Nat.le_trans (o i) (inc a i hi)) (by omega)
  have u := freeCount (D:=D) fair same law small es
    (fun t ht => width t (List.mem_append.mpr (.inl ht))) v z ed agree
    (fun a i hi => Nat.le_trans (costSub (spike i) es (es++tags) (List.sublist_append_left _ _)) (inc a i hi))
  have t := Nat.le_of_mul_le_mul_left (Nat.le_trans u failures) pos
  have b : T (active es++tags) = T (active es) + T tags := by
    rw [T,List.filter_append,List.length_append];rfl
  have c : T (active es) ≤ (active es).length := List.length_filter_le _ _
  rw [List.length_append] at h
  omega

end Sparse.Split
#print axioms Sparse.Split.freeCount
#print axioms Sparse.Split.costSub
#print axioms Sparse.Split.thin
#print axioms Sparse.Split.residual
