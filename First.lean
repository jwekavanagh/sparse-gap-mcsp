import Inverse

namespace Sparse.Cut
open Sparse.Elim Sparse.Pack
variable {ι : Type} {m w : Nat}

theorem nilCost (xs : List ι) : (xs.map (fun _ => 0 : ι → Nat)).sum = 0 := by
  induction xs <;> simp_all

theorem part (xs : List ι) (i : ι) (f : ι → Nat) (h : i ∈ xs) :
    f i ≤ (xs.map f).sum := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem h
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  omega

theorem noRepeat (xs : List ι)
    (h : ∀ i, ∃ f : ι → Nat, f i = 1 ∧ (xs.map f).sum ≤ 1) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons] at h
    apply List.nodup_cons.mpr
    constructor
    · obtain ⟨f,a,b⟩ := h i
      intro k
      have := part xs i f k
      omega
    · apply ih
      intro j
      obtain ⟨f,a,b⟩ := h j
      exact ⟨f,a,by omega⟩

theorem billSplit (cs : List (Check ι)) (f : ι → Nat) :
    bill f (cs.map equation) = treeBill f cs + rootBill f cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | mk t e =>
      unfold bill treeBill rootBill at *
      simp only [push] at ih
      cases t <;> simp only [List.map_cons,List.sum_cons,equation,weight,push] <;> omega

def forest (t : Chain ι) := (system t).map equation

theorem total (t : Chain ι) (f : Label t → Nat) :
    bill f (forest t) = load t (fun i => f (.inl i)) +
      ((roots t).map (fun j => degree t j * f (.inr j))).sum +
      ((roots t).map (fun j => f (.inr j))).sum := by
  rw [forest,billSplit,system,treeWeights,rootWeights]

def first (t : Chain (Source m w)) : Label t → Bool
  | .inl (.inl i) => decide (reads t i = 1)
  | _ => false

def guess (t : Chain (Source m w)) := predictions (first t) (forest t)

theorem rawBill (t : Chain (Source m w)) (i : Fin m) :
    bill (Sum.elim (spike i) (fun _ => 0)) (forest t) = reads t i := by
  rw [total]
  simp [reads,nilCost]

theorem distinct (t : Chain (Source m w)) : ((guess t).map Prod.fst).Nodup := by
  apply noRepeat
  intro k
  by_cases h : first t k = true
  · match k with
    | .inl (.inl i) =>
      simp [first] at h
      let f : Label t → Nat := Sum.elim (spike i) (fun _ => 0)
      refine ⟨f,by simp [f,spike],?_⟩
      rw [guess,(accounting _ _ _).1]
      have z : (fun j => if first t j then f j else 0) = f := by
        funext j
        match j with
        | .inl (.inl l) =>
          by_cases d : i = l
          · subst l; simp [first,h]
          · simp [f,spike,d]
        | .inl (.inr _) | .inr _ => simp [f,spike]
      rw [z,rawBill,h]; exact Nat.le_refl _
    | .inl (.inr _) | .inr _ => contradiction
  · let f : Label t → Nat := fun i => if first t i then 0 else 1
    refine ⟨f,by simp [f,h],?_⟩
    rw [guess,(accounting _ _ _).1]
    have z : (fun j => if first t j then f j else 0) = fun _ => 0 := by
      funext j; cases e : first t j <;> simp [f,e]
    rw [z]
    simp [bill,show weight (fun _ : Label t => 0) = fun _ => 0 from funext zeroWeight,nilCost]

def env (t : Chain (Source m w)) (x : Fin m → Bool) (z : Fin w → Bool)
    (a : Wire t → Bool) : Label t → Bool := Sum.elim (feed x z) a

theorem extend (t : Chain (Source m w)) (x : Fin m → Bool) (z : Fin w → Bool)
    (a : Wire t → Bool) (h : ok (env t x z a) (reduced (first t) (forest t))) :
    ∃ y, eval t (feed y z) = true ∧ a = trace t (feed y z) ∧
      ∀ i, reads t i ≠ 1 → y i = x i := by
  obtain ⟨v,hv,fix⟩ := liftChecks (first t) (env t x z a) (system t) h (distinct t)
  let y := fun i => v (.inl (.inl i))
  have eq : v = env t y z a := by
    funext j
    match j with
    | .inl (.inl _) => rfl
    | .inl (.inr (.inl r)) => exact fix (.inl (.inr (.inl r))) rfl
    | .inl (.inr (.inr r)) => exact fix (.inl (.inr (.inr r))) rfl
    | .inr r => exact fix (.inr r) rfl
  rw [eq] at hv
  have k := (graph t (feed y z) a).mp hv
  exact ⟨y,k.1,k.2,fun i hi => fix (.inl (.inl i)) (by simp [first,hi])⟩

end Sparse.Cut
#print axioms Sparse.Cut.nilCost
#print axioms Sparse.Cut.part
#print axioms Sparse.Cut.noRepeat
#print axioms Sparse.Cut.billSplit
#print axioms Sparse.Cut.total
#print axioms Sparse.Cut.rawBill
#print axioms Sparse.Cut.distinct
#print axioms Sparse.Cut.extend
