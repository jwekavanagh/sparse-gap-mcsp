import Tokens
import Groups

namespace Sparse.Stage
open Sparse.Cut Sparse.Elim
variable {ι α : Type}

def charge (w : ι → Nat) (rs : List (Mark ι α)) := ((targets rs).map w).sum

def consumers (body : α → Expr ι) (w : ι → Nat) (rs : List (Mark ι α)) :=
  ((rs.map Mark.item).map fun a => weight w (body a)).sum - charge w rs

theorem pay (body : α → Expr ι) (w : ι → Nat) (rs : List (Mark ι α))
    (valid : ∀ r ∈ rs, Valid body r) :
    consumers body w rs + charge w rs = ((rs.map Mark.item).map fun a => weight w (body a)).sum := by
  apply Nat.sub_add_cancel
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    rw [List.forall_mem_cons] at valid
    specialize ih valid.2
    rw [List.map_cons,List.map_cons,List.sum_cons]
    unfold charge targets at ih ⊢
    cases e : r.target with
    | none =>
      simp only [List.filterMap_cons,e]
      omega
    | some i =>
      obtain ⟨z,h⟩ := valid.1 i e
      have k := peelCost h w
      simp only [List.filterMap_cons,e,List.map_cons,List.sum_cons]
      omega

theorem targetSum (p : ι → Bool) (w : ι → Nat) (rs : List (Guard ι)) :
    ((remove p (targets rs)).map w).sum = charge (fun i => if p i then 0 else w i) rs := by
  unfold charge remove
  generalize targets rs = s
  induction s with
  | nil => rfl
  | cons i s ih =>
    cases h : p i <;> simp [h,ih]

theorem charged (p : ι → Bool) (rs : List (Guard ι))
    (valid : ∀ r ∈ rs, Valid id r) :
    ∃ gs : List (Guard ι), ∃ ws : List (Write ι),
      gs.map Mark.item = reduced p (rs.map Mark.item) ∧
      ws.map Mark.item = predictions p (rs.map Mark.item) ∧
      (∀ g ∈ gs, Valid id g) ∧ (∀ w ∈ ws, Valid Prod.snd w) ∧
      (targets gs ++ targets ws).Perm (remove p (targets rs)) ∧
      Chunks p rs ws ∧ ∀ w : ι → Nat,
        charge w gs + charge w ws = charge (fun i => if p i then 0 else w i) rs ∧
        consumers id w gs + consumers Prod.snd w ws =
          consumers id (fun i => if p i then 0 else w i) rs := by
  obtain ⟨g,w,a,b,c,d,e,j⟩ := routed p rs valid
  refine ⟨g,w,a,b,d,e,c,j,fun f => ?_⟩
  have k := Sparse.Groups.sumPerm (c.map f)
  rw [List.map_append,List.sum_append,targetSum] at k
  refine ⟨k,?_⟩
  have p1 := pay id f g d
  have p2 := pay Prod.snd f w e
  have p3 := pay id (fun i => if p i then 0 else f i) rs valid
  rw [a] at p1
  rw [b] at p2
  have z := (accounting p (rs.map Mark.item) f).2
  unfold bill at z
  change charge f g + charge f w = _ at k
  change _ + _ = ((reduced p (rs.map Mark.item)).map (weight f)).sum at p1
  change _ + _ = ((rs.map Mark.item).map (weight (fun i => if p i then 0 else f i))).sum at p3
  omega

end Sparse.Stage
#print axioms Sparse.Stage.pay
#print axioms Sparse.Stage.targetSum
#print axioms Sparse.Stage.charged
