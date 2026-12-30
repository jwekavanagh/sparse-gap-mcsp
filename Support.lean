import Init

namespace Sparse

def extend {α : Type} (x : α → Bool) (b : Bool) : Option α → Bool
  | none => b
  | some i => x i

/-- A new wire is available to every subsequent gate. Input sources may
include both constants and witnesses. Unary phases are absorbed by masks. -/
inductive Circuit : (α : Type) → Nat → ((α → Bool) → Bool) → Prop
  | out {α} (i : α) (p : Bool → Bool) : Circuit α 0 (fun x => p (x i))
  | gate {α g f} (i j : α) (p : Bool → Bool → Bool)
      (tail : Circuit (Option α) g f) :
      Circuit α (g+1) (fun x => f (extend x (p (x i) (x j))))

def Supports {α : Type} (s : List α) (f : (α → Bool) → Bool) :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

theorem cut {α : Type} (s : List (Option α)) (i j : α)
    (p : Bool → Bool → Bool) (f : (Option α → Bool) → Bool) (h : Supports s f) :
    ∃ t : List α, t.length ≤ s.length+1 ∧
      Supports t (fun x => f (extend x (p (x i) (x j)))) := by
  classical
  let r := s.filterMap id
  have mem (a : α) (ha : some a ∈ s) : a ∈ r :=
    List.mem_filterMap.mpr ⟨some a,ha,rfl⟩
  by_cases hn : none ∈ s
  · have lt : r.length < s.length := by
      obtain ⟨l,k,eq⟩ := List.append_of_mem hn
      have a := List.length_filterMap_le (f := @id (Option α)) (l := l)
      have b := List.length_filterMap_le (f := @id (Option α)) (l := k)
      simp only [r,eq,List.filterMap_append,List.filterMap_cons,id,List.length_append,
        List.length_cons]
      omega
    refine ⟨i::j::r, by simp; omega, ?_⟩
    intro x y e
    apply h
    rintro (_|a) ha
    · simp only [extend,e i (by simp),e j (by simp)]
    · exact e a (by simp [mem a ha])
  · refine ⟨r,Nat.le.step (List.length_filterMap_le _ _),?_⟩
    intro x y e
    apply h
    rintro (_|a) ha
    · contradiction
    · exact e a (mem a ha)

theorem support {α g f} (c : Circuit α g f) :
    ∃ s : List α, s.length ≤ g+1 ∧ Supports s f := by
  induction c with
  | out i p =>
    refine ⟨[i],by simp,?_⟩
    intro x y e
    exact congrArg p (e i (by simp))
  | gate i j p _ ih =>
    obtain ⟨s,b,h⟩ := ih
    obtain ⟨t,k,w⟩ := cut s i j p _ h
    exact ⟨t,by omega,w⟩

abbrev Source (m w : Nat) := Sum (Fin m) (Sum (Fin w) Bool)
def feed {m w} (x : Fin m → Bool) (z : Fin w → Bool) : Source m w → Bool
  | .inl i => x i
  | .inr (.inl i) => z i
  | .inr (.inr b) => b

def Accept {m w} (f : (Source m w → Bool) → Bool) (x : Fin m → Bool) :=
  ∃ z, f (feed x z) = true

theorem cube {m w g} {f : (Source m w → Bool) → Bool} (c : Circuit _ g f)
    {x} (h : Accept f x) :
    ∃ s : List (Fin m), s.length ≤ g+1 ∧
      ∀ y, (∀ i ∈ s, x i = y i) → Accept f y := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨s,b,u⟩ := support c
  refine ⟨s.filterMap (Sum.elim some (fun _ => none)), Nat.le_trans (List.length_filterMap_le _ _) b, ?_⟩
  intro y e
  refine ⟨z, Eq.trans (u _ (feed x z) ?_) hz⟩
  rintro (i|i) hi
  · exact (e i (List.mem_filterMap.mpr ⟨.inl i,hi,rfl⟩)).symm
  · cases i <;> rfl

end Sparse
#print axioms Sparse.cut
#print axioms Sparse.support
#print axioms Sparse.cube


namespace Sparse

theorem partition {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun a => !(p a)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => cases h : p a <;> simp [h] <;> omega

theorem volume {m : Nat} (k : Nat) (s : List (Fin m)) (x : Fin m → Bool)
    (l : List (Fin m → Bool)) (dim : k+s.length ≤ m)
    (covers : ∀ y, (∀ i ∈ s, x i = y i) → y ∈ l) :
    2^k ≤ l.length := by
  induction k generalizing s x l with
  | zero =>
    have := List.length_pos_of_mem (covers x (by simp))
    rw [Nat.pow_zero]; omega
  | succ k ih =>
    have ex : ∃ i, i ∉ s := by
      apply Classical.byContradiction
      intro h
      have sub : List.finRange m ⊆ s := by
        intro i _
        exact Classical.byContradiction fun hi => h ⟨i,hi⟩
      have := (List.nodup_finRange m).length_le_of_subset sub
      simp at this
      omega
    obtain ⟨i,hi⟩ := ex
    have half (b : Bool) (p : (Fin m → Bool) → Bool)
        (hp : ∀ y, y i = b → p y = true) : 2^k ≤ (l.filter p).length := by
      let z := fun j => if j = i then b else x j
      apply ih (i::s) z _ (by simp; omega)
      intro y hy
      refine List.mem_filter.mpr ⟨covers y ?_, hp y ?_⟩
      · intro j hj
        have ne : j ≠ i := by intro eq; exact hi (eq ▸ hj)
        simpa [z,ne] using hy j (by simp [hj])
      · simpa [z] using (hy i (by simp)).symm
    have a := half true (fun y => y i) (by simp)
    have b := half false (fun y => !(y i)) (by simp)
    have e := partition l (fun y => y i)
    rw [Nat.pow_succ]
    omega

theorem lower {m w g M} {f : (Source m w → Bool) → Bool} (c : Circuit _ g f)
    {x} (h : Accept f x) (l : List (Fin m → Bool))
    (covers : ∀ y, Accept f y → y ∈ l) (small : l.length ≤ 2^M) :
    m ≤ g+1+M := by
  obtain ⟨s,b,u⟩ := cube c h
  apply Classical.byContradiction
  intro ne
  have v := volume (M+1) s x l (by omega) (fun y e => covers y (u y e))
  have pos : 0 < 2^M := Nat.pow_pos (by decide)
  rw [Nat.pow_succ] at v
  omega

end Sparse
#print axioms Sparse.partition
#print axioms Sparse.volume
#print axioms Sparse.lower

