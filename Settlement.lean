import Disposition

namespace Sparse.Stage
open Sparse.Elim Sparse.Cut Sparse.Cascade
variable {ι η α : Type} {n d k : Nat} {gs hs : List (Guard ι)} {vs : List (Write ι)}
    {can free : ι → Prop} {pool rest : List ι}

theorem atomOne {f : ι → Nat} {i : ι} (e : f i = 1) : atLabel f i = atom i := by
  funext j
  by_cases h : i = j
  · subst j; simp [atLabel,atom,e]
  simp [atLabel,atom,h,Ne.symm h]

theorem atomZero {f : ι → Nat} {i : ι} (e : f i = 0) : atLabel f i = fun _ => 0 := by
  funext j
  simp [atLabel,e]

theorem filterMarks (f : ι → Nat) (p : Mark ι α → Bool) (rs : List (Mark ι α)) :
    charge f (rs.filter p) ≤ charge f rs := by
  unfold charge targets
  induction rs with
  | nil => exact .refl
  | cons r rs ih =>
    rw [List.filter_cons]
    cases e : p r <;> cases h : r.target <;> simp [h] <;> omega

structure Account (u : View ι η n free) (gs hs : List (Guard ι)) (vs : List (Write ι))
    (pool rest : List ι) (i : ι) (a : Slots) : Prop where
  usesEq : uses a = consumers id (atom i) gs
  rootsEq : roots a = charge (atom i) gs
  bound : a.lone ≤ a.targets
  status : i ∈ pool → (i ∈ rest ∧ countAt hs i ≤ 1) ∨ settled a
  detail : ∀ (req : ι → Nat) (r : Entry), r.slots = a → Legal r →
    ((req i = 0 ∧ r.refund = 0) ∨
     (req i = 1 ∧ r.refund = 6*a.privateUse+40*a.privateTarget)) →
    Detail u gs hs vs req i r

theorem account (u : View ι η n free) (s : Sweep d k can pool gs free rest hs vs)
    (valid : ∀ g ∈ gs, Valid id g) (i : ι) (hid : hidden u i = 1) :
    ∃ a, Account u gs hs vs pool rest i a ∧
      a.lone = charge (atom i) (singlesOnly u hs) := by
  obtain ⟨p,q,x,y,h⟩ := occurrence s valid i
  have z := sweepShape s valid
  have last : consumers id (atom i) hs + charge (atom i) hs = countAt hs i :=
    pay _ _ _ z.1
  refine ⟨⟨consumers Prod.snd (atom i) vs,charge (atom i) vs,p,q,
    consumers id (atom i) hs,charge (atom i) hs,charge (atom i) (singlesOnly u hs)⟩,
    ⟨x.symm,y.symm,filterMarks _ _ _,?_,?_⟩,rfl⟩
  · intro hi
    simp only [settled]
    rcases h with b|b
    · by_cases e : countAt hs i ≤ 1
      · exact .inl ⟨b.2 hi,e⟩
      exact .inr (.inr ⟨b.1,by omega⟩)
    exact .inr (.inl ⟨b.1,by omega⟩)
  · intro req r a l b
    refine ⟨l,?_,?_,?_,?_,?_,?_⟩
    all_goals try rw [a,atomOne hid]
    rcases b with b|b
    · simp [atomZero b.1,b.2,gross,charge,Pack.zeroWeight,nilCost,Function.comp_def]
    · rw [atomOne b.1,grossPay _ _ _ z.1,grossPay _ _ _ z.2.1,grossPay _ _ _ valid,b.2]
      dsimp only
      omega

end Sparse.Stage
#print axioms Sparse.Stage.atomOne
#print axioms Sparse.Stage.atomZero
#print axioms Sparse.Stage.filterMarks
#print axioms Sparse.Stage.account
