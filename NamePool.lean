import CountSite

namespace Sparse.Stage.Layout
open Sparse.Elim Sparse.Pack Sparse.Cut
open scoped Classical
variable {n w d k : Nat} {t : Chain (Source n w)}
    {gs hs : List (Guard (Label t))} {ws vs : List (Write (Label t))}
    {rest : List (Label t)} {free : Label t → Prop}
    (a : Layout t ws)

noncomputable def pool : List (Label t) :=
  ((Pack.roots t).filter fun j => decide (2 ≤ degree t j ∧ degree t j ≤ 8 ∧
    ∀ i, a.site i ≠ .inr j)).map Sum.inr

theorem outside (i : Fin n) : a.site i ∉ a.pool := by
  intro h
  obtain ⟨j,g,b⟩ := List.mem_map.mp h
  have v : 2 ≤ degree t j ∧ degree t j ≤ 8 ∧ ∀ i, a.site i ≠ .inr j :=
    of_decide_eq_true (List.mem_filter.mp g).2
  exact v.2.2 i b.symm

theorem distinct : a.pool.Nodup := by
  unfold pool
  rw [List.Nodup,List.pairwise_map]
  exact List.Pairwise.imp (fun {_ _} h e => h (Sum.inr.inj e)) ((Extract.rootsND t).filter _)

theorem eligible : ∀ i ∈ a.pool, remain (variableSite t) (first t) i := by
  intro i h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact ⟨trivial,rfl⟩

variable (s : Sweep d k (remain (variableSite t) (first t)) a.pool gs free rest hs vs)

noncomputable def request : Label t → Nat
  | .inl _ => 0
  | .inr j =>
    let u := a.view s a.outside
    if Sum.inr j ∈ a.pool ∧ charge (atom (.inr j)) (singlesOnly u hs) = 0 ∧
        ¬(Sum.inr j ∈ rest ∧ countAt hs (.inr j) ≤ 1) ∧
        (∀ z ∈ vs, z.item.1 = .inr j → 1 ≤ weight (hidden u) z.item.2)
    then 1 else 0

theorem saved (z : Write (Label t)) (h : z ∈ vs) :
    a.request s z.item.1 ≤ weight (hidden (a.view s a.outside)) z.item.2 := by
  cases e : z.item.1 with
  | inl => exact Nat.zero_le _
  | inr j =>
    simp only [request]
    split
    · rename_i g
      exact g.2.2.2 z h e
    exact Nat.zero_le _

theorem unseen {j : Label t} (ne : ∀ i, a.site i ≠ j) :
    hidden (a.view s a.outside) j = 1 := by
  have h : ¬∃ i, a.site i = j := fun ⟨i,e⟩ => ne i e
  simp [hidden,view,lookup,h]

theorem policy : Policy t (a.view s a.outside) ws hs a.pool rest (a.request s) := by
  refine ⟨fun _ => rfl,?_,?_,?_,?_,?_⟩
  · intro i h
    rcases a.spec i with b|b
    · rw [← b] at h
      simp [hidden,view,hit] at h
    exact b.1
  · intro i e
    apply a.unseen s
    intro j b
    rcases a.spec j with h|⟨_,l,h,_⟩ <;> rw [h] at b
    · cases b; contradiction
    contradiction
  · intro i h
    by_cases b : ∃ j, a.site j = .inr i
    · obtain ⟨j,hj⟩ := b
      rcases a.spec j with f|⟨_,l,f,g,_,m⟩ <;> rw [f] at hj
      · contradiction
      cases hj
      exact ⟨g,m⟩
    have := a.unseen s (j:=.inr i) (fun j g => b ⟨j,g⟩)
    omega
  · intro i h f g
    refine List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨Extract.allRoots t i,?_⟩,rfl⟩
    apply decide_eq_true
    refine ⟨f,g,?_⟩
    intro j e
    rw [← e] at h
    simp [hidden,view,hit] at h
  · intro i
    simp only [request]
    split
    · rename_i h
      obtain ⟨j,hj,e⟩ := List.mem_map.mp h.1
      cases e
      have v : 2 ≤ degree t i ∧ degree t i ≤ 8 ∧ ∀ l, a.site l ≠ .inr i :=
        of_decide_eq_true (List.mem_filter.mp hj).2
      exact .inr ⟨a.unseen s v.2.2,v.1,v.2.1,rfl,h.2.1,h.2.2.1⟩
    exact .inl rfl

end Sparse.Stage.Layout
#print axioms Sparse.Stage.Layout.outside
#print axioms Sparse.Stage.Layout.distinct
#print axioms Sparse.Stage.Layout.eligible
#print axioms Sparse.Stage.Layout.saved
#print axioms Sparse.Stage.Layout.unseen
#print axioms Sparse.Stage.Layout.policy
