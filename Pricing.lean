import Overhead

namespace Sparse.Stage
open Sparse.Elim Sparse.Pack Sparse.Cut Sparse.Cascade
open scoped Classical
variable {n w d k : Nat} {η : Type} {t : Chain (Source n w)}
    {gs hs : List (Guard (Label t))} {ws vs : List (Write (Label t))}
    {pool rest : List (Label t)} {free : Label t → Prop}
    {req : Label t → Nat} {u : View (Label t) η n free}

/-- Conditions on the selected names and requests. -/
structure Policy (t : Chain (Source n w)) {free : Label t → Prop}
    (u : View (Label t) η n free) (ws : List (Write (Label t)))
    (hs : List (Guard (Label t))) (pool rest : List (Label t)) (req : Label t → Nat) : Prop where
  input : ∀ i, req (.inl i) = 0
  edit : ∀ i, hidden u (.inl (.inl i)) = 1 → reads t i = 1
  ext : ∀ i, onlyRaw i = 0 → hidden u (.inl i) = 1
  name : ∀ i, hidden u (.inr i) = 0 → 2 ≤ degree t i ∧
    1 ≤ consumers Prod.snd (atom (.inr i)) ws + charge (atom (.inr i)) ws
  small : ∀ i, hidden u (.inr i) = 1 → 2 ≤ degree t i → degree t i ≤ 8 → Sum.inr i ∈ pool
  ask : ∀ i, req (.inr i) = 0 ∨
    (hidden u (.inr i) = 1 ∧ 2 ≤ degree t i ∧ degree t i ≤ 8 ∧ req (.inr i) = 1 ∧
      charge (atom (.inr i)) (singlesOnly u hs) = 0 ∧
      ¬(Sum.inr i ∈ rest ∧ countAt hs (.inr i) ≤ 1))

def nameCount (t : Chain (Source n w)) {free : Label t → Prop}
    (u : View (Label t) η n free) : Label t → Nat
  | .inl _ => 0
  | .inr i => 1 - hidden u (.inr i)

noncomputable def lowName (t : Chain (Source n w)) {free : Label t → Prop}
    (u : View (Label t) η n free) (gs : List (Guard (Label t))) (i : Label t) :=
  if countAt gs i ≤ 2 then nameCount t u i else 0

def regular (t : Chain (Source n w)) {free : Label t → Prop}
    (u : View (Label t) η n free) : Label t → Prop
  | .inl i => 2 ≤ income t (.inl i)
  | .inr i => hidden u (.inr i) = 1 ∧ 9 ≤ degree t i

def reducedPrice (t : Chain (Source n w)) {free : Label t → Prop}
    (u : View (Label t) η n free) (hs : List (Guard (Label t))) (rest : List (Label t))
    (req : Label t → Nat) : Label t → Prop
  | .inl _ => False
  | .inr i => hidden u (.inr i) = 1 ∧ 2 ≤ degree t i ∧ degree t i ≤ 8 ∧
      (req (.inr i) = 1 ∨ (Sum.inr i ∈ rest ∧ countAt hs (.inr i) ≤ 1))

structure Priced (t : Chain (Source n w)) {free : Label t → Prop}
    (u : View (Label t) η n free) (gs hs : List (Guard (Label t)))
    (ws vs : List (Write (Label t))) (rest : List (Label t)) (req : Label t → Nat)
    (i : Label t) (row : Entry) : Prop where
  detail : Detail u gs hs vs req i row
  supply : row.supply = income t i
  extra : row.extra ≤ overhead t rest hs i
  ordinary : row.ordinary = lowName t u gs i
  count : row.ordinary + row.visible = nameCount t u i
  full : regular t u i → row.full = consumers Prod.snd (atom i) ws +
    charge (atom i) ws ∧ row.bonus = 1
  discount : reducedPrice t u hs rest req i → row.full = consumers Prod.snd (atom i) ws ∧
    row.discount = charge (atom i) ws

theorem priceRows {K} (packed : Packed K t) (r : Run (variableSite t) (first t) (indexed t) gs ws d)
    (s : Sweep d k (remain (variableSite t) (first t)) pool gs free rest hs vs)
    (p : Policy t u ws hs pool rest req) (i : Label t) :
    ∃ row, Priced t u gs hs ws vs rest req i row := by
  cases i with
  | inl i =>
    cases i with
    | inl j =>
      obtain ⟨a,b⟩ := rawAccount r s u j (p.input _) (p.edit j)
      exact ⟨_,a,b.symm,Nat.zero_le _,by simp [lowName,nameCount],rfl,
        by simp [regular,b],by simp [reducedPrice]⟩
    | inr j =>
      obtain ⟨row,a,b,c,e,f,g⟩ := sourceAccount r s u (.inr j) (p.ext _ rfl) rfl (p.input _)
      have z := (inputSplit r (.inr j) rfl).1
      refine ⟨row,a,b,by rw [f]; exact Nat.zero_le _,by simp [lowName,nameCount,c],
        by simp [nameCount,c,e],fun h => ?_,by simp [reducedPrice]⟩
      obtain ⟨m,l⟩ := g h
      exact ⟨by omega,l⟩
  | inr i =>
    by_cases hid : hidden u (.inr i) = 1
    · by_cases fan : 2 ≤ degree t i
      · have q := (p.ask i).imp_right (fun g => g.2.2)
        obtain ⟨row,a,b,c,e,f,g,j⟩ := gateAccount r s u i hid fan (p.small i hid fan) q
        refine ⟨row,a,b,?_,by simp [lowName,nameCount,c,hid],by simp [nameCount,c,e,hid],
          fun h => g h.2,fun h => j h.2.2.2 h.2.2.1⟩
        unfold overhead
        split at f <;> split <;> first | omega | contradiction
      have z := (p.ask i).resolve_right (fun g => fan g.2.1)
      by_cases one : degree t i = 1
      · obtain ⟨row,a,b,c,e,f⟩ := cutAccount r s u i hid one z
        exact ⟨row,a,b,by simp [f,overhead,artificial,one],by simp [lowName,nameCount,c,hid],
          by simp [nameCount,c,e,hid],by simp [regular,one],by simp [reducedPrice,one]⟩
      have := Extract.positive t packed i
      exact False.elim (by omega)
    have vis : hidden u (.inr i) = 0 := by
      unfold hidden at hid ⊢
      cases b : u.label (.inr i) <;> simp [b] at hid ⊢
    have z := (p.ask i).resolve_right (fun g => hid g.1)
    obtain ⟨f,h⟩ := p.name i vis
    obtain ⟨row,a,b,c,e,g⟩ := nameAccount (gs:=gs) (hs:=hs) (vs:=vs) u i z vis f (highName r i h)
    exact ⟨row,a,b,by rw [g]; exact Nat.zero_le _,by simp [lowName,nameCount,c,vis],
      by simp [nameCount,e,vis],by simp [regular,vis],by simp [reducedPrice,vis]⟩

end Sparse.Stage
#print axioms Sparse.Stage.priceRows
