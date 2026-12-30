import Tariff

namespace Sparse.Select
open scoped Classical
variable {ι β : Type}

def acceptable (f : β → List ι) (r : ι → Prop) (v : β) :=
  2 ≤ (f v).length ∨ ∃ i, f v = [i] ∧ r i

def isolated (f : β → List ι) (xs : List β) :=
  ∀ i, (xs.filter fun x => decide (f x = [i])).length ≤ 1

def conflict (f : β → List ι) (b : List β) :=
  (∃ v, b = [v] ∧ f v = []) ∨ ∃ v w i, b = [v,w] ∧ f v = [i] ∧ f w = [i]

structure Parts (f : β → List ι) (r : ι → Prop) (xs keep ask : List β)
    (bad : List (List β)) : Prop where
  sub : keep.Sublist xs
  perm : xs.Perm (keep ++ ask ++ bad.flatten)
  ok : ∀ v ∈ keep, acceptable f r v
  once : isolated f keep
  small : ∀ v ∈ ask, ∃ i, f v = [i] ∧ ¬r i
  pairs : ∀ b ∈ bad, conflict f b

theorem pairOff (f : β → List ι) (r : ι → Prop) (xs : List β) :
    ∃ keep ask bad, Parts f r xs keep ask bad := by
  induction xs with
  | nil => exact ⟨[],[],[],.slnil,.nil,by simp,by simp [isolated],by simp,by simp⟩
  | cons v xs ih =>
    obtain ⟨ys,zs,bs,p⟩ := ih
    have push (good : acceptable f r v) (none : ∀ i, f v = [i] → ∀ w ∈ ys, f w ≠ [i]) :
        Parts f r (v::xs) (v::ys) zs bs := by
      refine ⟨p.sub.cons_cons _,p.perm.cons _,List.forall_mem_cons.mpr ⟨good,p.ok⟩,?_,p.small,p.pairs⟩
      intro i
      rw [List.filter_cons]
      split
      · rename_i h
        have a : (ys.filter fun x => decide (f x = [i])) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro w hw
          simp [none i (of_decide_eq_true h) w hw]
        rw [a];exact Nat.le_refl _
      exact p.once i
    cases e : f v with
    | nil =>
      refine ⟨ys,zs,[v]::bs,p.sub.cons _,?_,p.ok,p.once,p.small,
        List.forall_mem_cons.mpr ⟨.inl ⟨v,rfl,e⟩,p.pairs⟩⟩
      exact (p.perm.cons _).trans (List.perm_middle.symm)
    | cons i l =>
      cases l with
      | cons j l => exact ⟨_,_,_,push (.inl (by simp [e])) (by simp [e])⟩
      | nil =>
        by_cases h : r i
        · by_cases b : ∃ w ∈ ys, f w = [i]
          · obtain ⟨w,hw,d⟩ := b
            obtain ⟨u,l,rfl⟩ := List.append_of_mem hw
            have sub : (u++l).Sublist (u++w::l) := (List.Sublist.cons w (List.Sublist.refl l)).append_left u
            refine ⟨u++l,zs,[v,w]::bs,(sub.trans p.sub).cons v,?_,fun j hj => p.ok j (sub.subset hj),
              fun j => Nat.le_trans (sub.filter _).length_le (p.once j),p.small,
              List.forall_mem_cons.mpr ⟨.inr ⟨v,w,i,rfl,e,d⟩,p.pairs⟩⟩
            have a := ((List.perm_middle (a:=w) (l₁:=u) (l₂:=l)).append_right zs).append_right bs.flatten
            apply ((p.perm.trans a).cons v).trans
            exact (List.Perm.cons v (List.perm_middle (l₁:=u++l++zs) (l₂:=bs.flatten)).symm).trans List.perm_middle.symm
          refine ⟨_,_,_,push (.inr ⟨i,e,h⟩) ?_⟩
          intro j eq w hw z
          rw [e] at eq
          cases eq
          exact b ⟨w,hw,z⟩
        refine ⟨ys,v::zs,bs,p.sub.cons _,?_,p.ok,p.once,
          List.forall_mem_cons.mpr ⟨⟨i,e,h⟩,p.small⟩,p.pairs⟩
        exact (p.perm.cons _).trans ((List.perm_middle.symm).append_right _)

end Sparse.Select
#print axioms Sparse.Select.pairOff
