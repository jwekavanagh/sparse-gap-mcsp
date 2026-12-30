import InitialSplit

namespace Sparse.Stage
open Sparse.Elim Sparse.Pack Sparse.Cut Sparse.Cascade
open scoped Classical
variable {n w d k : Nat} {η : Type} {t : Chain (Source n w)}
    {gs hs : List (Guard (Label t))} {ws vs : List (Write (Label t))}
    {pool rest : List (Label t)} {free : Label t → Prop}
    {req : Label t → Nat}

theorem gateAccount (r : Run (variableSite t) (first t) (indexed t) gs ws d)
    (s : Sweep d k (remain (variableSite t) (first t)) pool gs free rest hs vs)
    (u : View (Label t) η n free) (i : Wire t) (hid : hidden u (.inr i) = 1)
    (fan : 2 ≤ degree t i) (small : degree t i ≤ 8 → Sum.inr i ∈ pool)
    (rule : req (.inr i) = 0 ∨
      (degree t i ≤ 8 ∧ req (.inr i) = 1 ∧
       charge (atom (.inr i)) (singlesOnly u hs) = 0 ∧
       ¬(Sum.inr i ∈ rest ∧ countAt hs (.inr i) ≤ 1))) :
    ∃ row, Detail u gs hs vs req (.inr i) row ∧ row.supply = income t (.inr i) ∧
      row.ordinary = 0 ∧ row.visible = 0 ∧
      row.extra ≤ (if Sum.inr i ∈ rest ∧ countAt hs (.inr i) ≤ 1 then 66 else 0) ∧
      (9 ≤ degree t i → row.full = consumers Prod.snd (atom (.inr i)) ws +
        charge (atom (.inr i)) ws ∧ row.bonus = 1) ∧
      (req (.inr i) = 1 ∨ (Sum.inr i ∈ rest ∧ countAt hs (.inr i) ≤ 1) →
        degree t i ≤ 8 → row.full = consumers Prod.snd (atom (.inr i)) ws ∧
        row.discount = charge (atom (.inr i)) ws) := by
  obtain ⟨a,h,l⟩ := account u s r.2.2.1 (.inr i) hid
  obtain ⟨b,c⟩ := gateSplit r i
  rw [Nat.add_comm] at b
  have out := Nat.le.intro c
  by_cases low : degree t i ≤ 8
  · have ok : if Sum.inr i ∈ rest ∧ countAt hs (.inr i) ≤ 1 then req (.inr i) = 0
        else if a.lone = 0 then req (.inr i) = 1 ∨ req (.inr i) = 0 else req (.inr i) = 0 := by
      rcases rule with z|⟨_,one,none,ne⟩
      · simp [z]
      simp [ne,l,none,one]
    obtain ⟨row,v,w,x,y,z,j⟩ := smallRoot (req:=req) h (small low) fan b out (by
      split at ok <;> split <;> first | exact ok | contradiction)
    refine ⟨row,v,w,z,j,by rw [x]; split <;> omega,fun g => by omega,fun q _ => ?_⟩
    obtain ⟨p,m⟩ := y q
    exact ⟨by omega,m⟩
  have zero : req (.inr i) = 0 := rule.resolve_right (fun v => low v.1)
  have v := bigRoot h zero (show 9 ≤ degree t i by omega) b out
  exact ⟨_,v,rfl,rfl,rfl,Nat.zero_le _,fun _ => ⟨by dsimp;omega,rfl⟩,
    fun _ g => False.elim (low g)⟩

theorem cutAccount (r : Run (variableSite t) (first t) (indexed t) gs ws d)
    (s : Sweep d k (remain (variableSite t) (first t)) pool gs free rest hs vs)
    (u : View (Label t) η n free) (i : Wire t) (hid : hidden u (.inr i) = 1)
    (fan : degree t i = 1) (zero : req (.inr i) = 0) :
    ∃ row, Detail u gs hs vs req (.inr i) row ∧ row.supply = income t (.inr i) ∧
      row.ordinary = 0 ∧ row.visible = 0 ∧ row.extra = 52 := by
  obtain ⟨a,h,_⟩ := account u s r.2.2.1 (.inr i) hid
  obtain ⟨b,c⟩ := gateSplit r i
  rw [← h.rootsEq] at b
  rw [← h.usesEq] at c
  exact ⟨_,h.detail req _ rfl (.cut a (by omega) (by omega) h.bound) (.inl ⟨zero,rfl⟩),
    by simp [income,fan],rfl,rfl,rfl⟩

theorem sourceAccount (r : Run (variableSite t) (first t) (indexed t) gs ws d)
    (s : Sweep d k (remain (variableSite t) (first t)) pool gs free rest hs vs)
    (u : View (Label t) η n free) (i : Source n w) (hid : hidden u (.inl i) = 1)
    (e : onlyRaw i = 0) (zero : req (.inl i) = 0) :
    ∃ row, Detail u gs hs vs req (.inl i) row ∧ row.supply = income t (.inl i) ∧
      row.ordinary = 0 ∧ row.visible = 0 ∧ row.extra = 0 ∧
      (2 ≤ income t (.inl i) →
        row.full = consumers Prod.snd (atom (.inl i)) ws ∧ row.bonus = 1) := by
  obtain ⟨a,h,_⟩ := account u s r.2.2.1 (.inl i) hid
  obtain ⟨b,c⟩ := inputSplit r i e
  obtain ⟨row,v,j,x,y,l,m⟩ := external h zero (by omega) (Nat.le.intro c)
  refine ⟨row,v,j,l,m,x,fun f => ?_⟩
  obtain ⟨p,q⟩ := y f
  exact ⟨by omega,q⟩

end Sparse.Stage
#print axioms Sparse.Stage.gateAccount
#print axioms Sparse.Stage.cutAccount
#print axioms Sparse.Stage.sourceAccount
