import Screen

namespace Sparse.Select
open Sparse.Stage Sparse.Elim Sparse.Pack Sparse.Cut Sparse.Affine Sparse.Cascade
open scoped Classical
variable {n w K H B R rounds passes m limit : Nat} {α : Type}
    {q : Law α} {raw : α → Vec n} {y : α → Fin w → Bool}
    {t : Chain (Source n w)} {val : α → Wire t → Bool}
    (z : Layout.Frame t q H B R K raw y val m rounds limit passes)

noncomputable def rate : Tariff t :=
  ⟨z.free,z.a.view z.sweep z.a.outside,z.hs,z.rest,z.a.request z.sweep⟩

def safe (v : Write (Label t)) := unchosen t z.seen v = true ∧ clean t v = true

structure Allocation where
  keep : List (Write (Label t))
  sel : List (Write (Label t))
  bad : List (List (Write (Label t)))
  kept : keep.Sublist z.ws
  paid : ∀ v ∈ keep, covered (priceAt (rate z) (grant (rate z)) v)
  single : isolated (unpaid (rate z)) keep
  keys : (sel.map (unpaid (rate z))).Nodup
  promotes : ∀ v ∈ sel, ∃ i, unpaid (rate z) v = [i] ∧
    reducedPrice t (rate z).u z.hs z.rest (rate z).req i
  conflicts : ∀ b ∈ bad, conflict (unpaid (rate z)) b
  disjoint : ∃ xs : List (Write (Label t)), xs.Sublist z.ws ∧ (∀ v ∈ xs, safe z v) ∧
    ∃ ys : List (Write (Label t)), xs.Perm ys ∧ (sel ++ bad.flatten).Sublist ys
  count : (once t).length ≤ z.seen.length + keep.length + 2*cuts t + 9*sel.length + 2*bad.length

theorem allocate : Nonempty (Allocation z) := by
  obtain ⟨xs,sub,num,h⟩ := screen z.run z.seen
  obtain ⟨keep,ask,bad,p⟩ := pairOff (unpaid (rate z)) (regular t (rate z).u) xs
  obtain ⟨sel,b,keys,u⟩ := askBound (rate z) z.run sub p
  have c := losses p
  have valid := z.run.2.2.2.1
  refine ⟨⟨keep,sel,bad,p.sub.trans sub,paidKeep _ p (fun i hi => valid i (sub.subset hi)),
    p.once,keys,fun v hv => requestKind _ p v (b.subset hv),p.pairs,
    ⟨xs,sub,h,_,p.perm,?_⟩,by omega⟩⟩
  exact (b.trans (List.sublist_append_right keep ask)).append_right _

theorem coverOf {err : Nat} (a : Allocation z)
    (small : 2*cuts t + 9*m + 2*a.bad.length ≤ err)
    (extend : ∃ b : Layout.Batch z.a H, Layout.OK q B R raw y val z.seen b ∧
      a.sel.length ≤ b.promo.keys.length) : Coverage z err := by
  obtain ⟨b,h,k⟩ := extend
  have := z.terminal b h
  have := a.count
  exact ⟨a.keep,a.kept,by omega,grant (rate z),fun i _ => grants _ a.single i,a.paid⟩

end Sparse.Select
#print axioms Sparse.Select.allocate
#print axioms Sparse.Select.coverOf
