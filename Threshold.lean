import Support

namespace Sparse
abbrev Word (n : Nat) := Fin n → Bool
abbrev Table (n : Nat) := Word n → Bool
def Cheap {n} (s : Nat) (t : Table n) :=
  ∃ g ≤ s, ∃ f : (Sum (Fin n) Bool → Bool) → Bool,
    Circuit _ g f ∧ ∀ x, t x = f (Sum.elim x id)

def Varies {n} (t : Table n) (i : Fin n) :=
  ∃ x y, (∀ j, j ≠ i → x j = y j) ∧ t x ≠ t y

theorem limited {n s} {t : Table n} (h : Cheap s t) :
    ∃ l : List (Fin n), l.length ≤ s+1 ∧ ∀ i, Varies t i → i ∈ l := by
  obtain ⟨g,b,f,c,e⟩ := h
  obtain ⟨l,a,u⟩ := support c
  refine ⟨l.filterMap (Sum.elim some (fun _ => none)),
    Nat.le_trans (List.length_filterMap_le _ _) (by omega),?_⟩
  rintro i ⟨x,y,hxy,d⟩
  apply Classical.byContradiction
  intro ne
  apply d
  rw [e x,e y]
  apply u
  rintro (j|j) hj
  · exact hxy j (fun eq => ne (List.mem_filterMap.mpr ⟨.inl j,hj,by simp [eq]⟩))
  · rfl

def total {α : Type} (l : List α) (p : α → Nat) := (l.map p).sum

theorem swap {α β : Type} (l : List α) (r : List β) (p : α → β → Nat) :
    total l (fun a => total r (p a)) = total r (fun b => total l (fun a => p a b)) := by
  induction l with
  | nil => induction r <;> simp [total] at * <;> omega
  | cons a l ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    rw [ih]
    clear ih
    induction r with
    | nil => simp
    | cons b r hr =>
      simp only [List.map_cons,List.sum_cons] at *
      omega

theorem budget {α : Type} (l : List α) (p : α → Nat) (k : Nat)
    (h : ∀ x ∈ l, p x ≤ k) : total l p ≤ l.length*k := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have b := h a (by simp)
    have d := ih (fun x hx => h x (by simp [hx]))
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

/-- r tests a coordinate using any collection of parallel edges.
Soundness only requires a detected edge to witness dependence. -/
theorem threshold {n s B} (bank : List (Table n))
    (cheap : ∀ t ∈ bank, Cheap s t) (r : Table n → Fin n → Bool)
    (sound : ∀ t i, r t i = true → Varies t i)
    (few : ∀ i, total bank (fun t => if r t i then 0 else 1) ≤ B) :
    n * bank.length ≤ bank.length * (s+1) + n*B := by
  let l := List.finRange n
  have ll : l.length = n := List.length_finRange
  have a := budget bank (fun t => total l (fun i => if r t i then 1 else 0)) (s+1) (by
    intro t ht
    obtain ⟨u,b,h⟩ := limited (cheap t ht)
    have sub : l.filter (r t) ⊆ u := by
      intro i hi
      exact h i (sound t i (List.mem_filter.mp hi).2)
    have c := List.Nodup.length_le_of_subset ((List.nodup_finRange n).filter (r t)) sub
    apply Nat.le_trans _ (Nat.le_trans c b)
    suffices ∀ v : List (Fin n), total v (fun i => if r t i then 1 else 0) =
        (v.filter (r t)).length from Nat.le_of_eq (this l)
    intro v
    induction v with
    | nil => rfl
    | cons i v ih => cases e : r t i <;> simp [total,e] at * <;> omega)
  have d := budget l (fun i => total bank (fun t => if r t i then 0 else 1)) B
    (fun i _ => few i)
  rw [ll, ← swap bank l (fun t i => if r t i then 0 else 1)] at d
  have split (v : List (Table n)) :
      total v (fun t => total l (fun i => if r t i then 1 else 0)) +
      total v (fun t => total l (fun i => if r t i then 0 else 1)) = n*v.length := by
    induction v with
    | nil => simp [total]
    | cons t v ih =>
      have e (u : List (Fin n)) : total u (fun i => if r t i then 1 else 0) +
          total u (fun i => if r t i then 0 else 1) = u.length := by
        induction u with
        | nil => rfl
        | cons i u hu => cases eq : r t i <;> simp [total,eq] at * <;> omega
      have z := e l
      simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at ih z ⊢
      omega
  rw [← split bank]
  exact Nat.add_le_add a d

end Sparse
#print axioms Sparse.limited
#print axioms Sparse.swap
#print axioms Sparse.budget
#print axioms Sparse.threshold
