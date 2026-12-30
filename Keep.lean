import PairOff

namespace Sparse.Stage
open Sparse.Pack Sparse.Cut Sparse.Elim Sparse.Select Sparse.Cascade
open scoped Classical
variable {n w : Nat} {t : Chain (Source n w)} (a : Tariff t)
    {xs keep ask : List (Write (Label t))} {bad : List (List (Write (Label t)))}

noncomputable def grant (i : Label t) (v : Write (Label t)) :=
  if unpaid a v = [i] then 1 else 0

theorem grants (h : isolated (unpaid a) keep) (i : Label t) :
    sum keep (grant a i) ≤ 1 := by
  apply Nat.le_trans _ (h i)
  clear h
  induction keep with
  | nil => exact .refl
  | cons v l ih =>
    change grant a i v + sum l (grant a i) ≤ _
    rw [List.filter_cons]
    by_cases b : unpaid a v = [i]
    · simp only [grant,b,decide_true,↓reduceIte,List.length_cons] at *
      omega
    simp only [grant,b,↓reduceIte,decide_false,Bool.false_eq_true,Nat.zero_add]
    exact ih

theorem paidKeep (p : Parts (unpaid a) (regular t a.u) xs keep ask bad)
    (h : ∀ v ∈ xs, Valid Prod.snd v) :
    ∀ v ∈ keep, covered (priceAt a (grant a) v) := by
  intro v hv
  have g := h _ (p.sub.subset hv)
  rcases p.ok v hv with b|⟨i,e,r⟩
  · exact ⟨discountLimit _ _ _,.inl (by rw [totalTickets a _ v g]; exact b)⟩
  exact bonusPaid a _ v g i e r (by simp [grant,e])

theorem losses {ι β : Type} {l ys zs : List β} {bs : List (List β)} {f : β → List ι}
    {r : ι → Prop} (p : Parts f r l ys zs bs) :
    l.length ≤ ys.length + zs.length + 2*bs.length := by
  have v : bs.flatten.length ≤ 2*bs.length := by
    have k := p.pairs
    clear p
    induction bs with
    | nil => exact .refl
    | cons x bs ih =>
      rw [List.forall_mem_cons] at k
      specialize ih k.2
      have s : x.length ≤ 2 := by
        rcases k.1 with ⟨_,rfl,_⟩|⟨_,_,_,rfl,_⟩ <;> simp
      rw [List.flatten_cons,List.length_append,List.length_cons]
      omega
  rw [p.perm.length_eq,List.length_append,List.length_append]
  omega

theorem requestKind (p : Parts (unpaid a) (regular t a.u) xs keep ask bad) :
    ∀ v ∈ ask, ∃ i, unpaid a v = [i] ∧ reducedPrice t a.u a.hs a.rest a.req i := by
  intro v hv
  obtain ⟨i,b,c⟩ := p.small v hv
  have u := (List.mem_filter.mp (show i ∈ unpaid a v by simp [b])).2
  exact ⟨i,b,(of_decide_eq_true u).resolve_left c⟩

end Sparse.Stage
#print axioms Sparse.Stage.grants
#print axioms Sparse.Stage.paidKeep
#print axioms Sparse.Stage.losses
#print axioms Sparse.Stage.requestKind
