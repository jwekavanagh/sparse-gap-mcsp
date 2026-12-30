import Pricing

namespace Sparse.Stage
open Sparse.Elim Sparse.Pack Sparse.Cut Sparse.Cascade
open scoped Classical
variable {ι η : Type} {n w : Nat} {t : Chain (Source n w)}
    {gs hs : List (Guard (Label t))} {ws vs ys : List (Write (Label t))}
    {rest : List (Label t)} {free : Label t → Prop}
    {req : Label t → Nat} {u : View (Label t) η n free}

theorem separateSums (f : ι → Nat) (zs : List (Write ι)) (h : ∀ z ∈ zs, Valid Prod.snd z) :
    sum zs (fun z => consumers Prod.snd f [z]) = consumers Prod.snd f zs ∧
    sum zs (fun z => charge f [z]) = charge f zs := by
  induction zs with
  | nil => exact ⟨rfl,rfl⟩
  | cons z zs ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨a,b⟩ := ih h.2
    constructor
    · exact (congrArg (consumers Prod.snd f [z] + ·) a).trans
        (appendConsumers f [z] zs (by simpa using h.1) h.2).symm
    · change charge f [z] + sum zs _ = _
      rw [b]
      unfold charge targets
      cases e : z.target <;> simp [e]

noncomputable def ticket (t : Chain (Source n w)) {free : Label t → Prop}
    (u : View (Label t) η n free) (hs : List (Guard (Label t))) (rest : List (Label t))
    (req : Label t → Nat) (tip : Label t → Write (Label t) → Nat)
    (i : Label t) (z : Write (Label t)) : Prediction :=
  if regular t u i then
    ⟨consumers Prod.snd (atom i) [z] + charge (atom i) [z],0,tip i z⟩
  else if reducedPrice t u hs rest req i then
    ⟨consumers Prod.snd (atom i) [z],charge (atom i) [z],0⟩
  else ⟨0,0,0⟩

theorem ticketLimit (valid : ∀ z ∈ ws, Valid Prod.snd z) (sub : ys.Sublist ws)
    {i : Label t} {row : Entry} (r : Priced t u gs hs ws vs rest req i row)
    (tip : Label t → Write (Label t) → Nat) (one : regular t u i → sum ys (tip i) ≤ 1) :
    let a := ticket t u hs rest req tip i
    sum ys (fun z => (a z).full) ≤ row.full ∧
    sum ys (fun z => (a z).discount) ≤ row.discount ∧
    sum ys (fun z => (a z).bonus) ≤ row.bonus := by
  obtain ⟨a,b⟩ := separateSums (atom i) ws valid
  have x : sum ys (fun z => consumers Prod.snd (atom i) [z]) ≤ consumers Prod.snd (atom i) ws :=
    Nat.le_trans (Sparse.Split.costSub _ _ _ sub) (Nat.le_of_eq a)
  have y : sum ys (fun z => charge (atom i) [z]) ≤ charge (atom i) ws :=
    Nat.le_trans (Sparse.Split.costSub _ _ _ sub) (Nat.le_of_eq b)
  have zero : sum ys (fun _ => 0) = 0 := nilCost _
  dsimp only
  by_cases h : regular t u i
  · simp only [ticket,h,↓reduceIte,add,zero,(r.full h).1,(r.full h).2]
    exact ⟨Nat.add_le_add x y,Nat.zero_le _,one h⟩
  by_cases g : reducedPrice t u hs rest req i
  · simp only [ticket,h,g,↓reduceIte,zero,(r.discount g).1,(r.discount g).2]
    exact ⟨x,y,Nat.zero_le _⟩
  simp [ticket,h,g,zero]

end Sparse.Stage
#print axioms Sparse.Stage.separateSums
#print axioms Sparse.Stage.ticketLimit
