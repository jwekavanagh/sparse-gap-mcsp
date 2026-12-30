import Support

namespace Sparse.Switch
variable {ι β : Type}

structure Test (ι : Type) where
  sees : ι → Prop
  out : (ι → Bool) → Bool
  localize : ∀ x y, (∀ i, sees i → x i = y i) → out x = out y

def touch (t : Test ι) (s : ι → Bool) := ∃ i, t.sees i ∧ s i = true

def change (s x : ι → Bool) (i : ι) := x i ^^ s i

def keep (ts : List (Test ι)) (x y : ι → Bool) :=
  ∀ t ∈ ts, t.out y = t.out x

/-- Two switches may share arbitrarily many read-only sites. -/
def apart (ts : List (Test ι)) (a b : ι → Bool) :=
  (∀ i, a i = true → b i = false) ∧ (∀ t ∈ ts, touch t a → ¬touch t b)

def reachable : List (ι → Bool) → (ι → Bool) → (ι → Bool) → Prop
  | [], x, y => y = x
  | s::ss, x, y => reachable ss x y ∨ ∃ z, reachable ss x z ∧ y = change s z

theorem fixed (ss : List (ι → Bool)) (x y : ι → Bool) (h : reachable ss x y)
    (i : ι) (p : ∀ s ∈ ss, s i = false) : y i = x i := by
  induction ss generalizing y with
  | nil => exact congrFun h i
  | cons s ss ih =>
    rw [List.forall_mem_cons] at p
    rcases h with k | ⟨z,k,rfl⟩
    · exact ih y k p.2
    · simp [change,p.1,ih z k p.2]

theorem preserves (ts : List (Test ι)) (ss : List (ι → Bool)) (x y : ι → Bool)
    (h : reachable ss x y) (pair : ss.Pairwise (apart ts))
    (single : ∀ s ∈ ss, keep ts x (change s x)) : keep ts x y := by
  induction ss generalizing y with
  | nil => rw [reachable] at h; subst y; exact fun _ _ => rfl
  | cons s ss ih =>
    rw [List.pairwise_cons] at pair
    rw [List.forall_mem_cons] at single
    rcases h with k | ⟨z,k,rfl⟩
    · exact ih y k pair.2 single.2
    intro t ht
    by_cases a : touch t s
    · refine Eq.trans (t.localize _ (change s x) ?_) (single.1 t ht)
      intro i hi
      have eq := fixed ss x z k i (by
        intro u hu
        cases b : u i with
        | false => rfl
        | true => exact False.elim ((pair.1 u hu).2 t ht a ⟨i,hi,b⟩))
      simp [change,eq]
    · refine Eq.trans (t.localize _ z ?_) (ih z k pair.2 single.2 t ht)
      intro i hi
      have b : s i ≠ true := fun e => a ⟨i,hi,e⟩
      simp [change,b]

theorem many (ts : List (Test ι)) (ss : List (ι → Bool)) (x : ι → Bool)
    (l : List β) (project : (ι → Bool) → β)
    (pair : ss.Pairwise (apart ts))
    (readout : ∀ s ∈ ss, ∃ i, s i = true ∧ ∃ f : β → Bool,
      ∀ y, f (project y) = y i)
    (cover : ∀ y, reachable ss x y → project y ∈ l) : 2^ss.length ≤ l.length := by
  induction ss generalizing l project with
  | nil => exact List.length_pos_of_mem (cover x rfl)
  | cons s ss ih =>
    rw [List.pairwise_cons] at pair
    obtain ⟨i,hi,f,hf⟩ := readout s (by simp)
    have same (y) (k : reachable ss x y) : y i = x i :=
      fixed ss x y k i (fun u hu => (pair.1 u hu).1 i hi)
    let p := fun z => decide (f z = x i)
    have rest := List.forall_mem_cons.mp readout |>.2
    have a := ih (l.filter p) project pair.2 rest (fun y k =>
      List.mem_filter.mpr ⟨cover y (.inl k),by simp [p,hf,same y k]⟩)
    have b := ih (l.filter fun z => !(p z)) (fun y => project (change s y)) pair.2
      (by
        intro u hu
        obtain ⟨j,hj,g,hg⟩ := rest u hu
        have d : s j = false := by
          cases e : s j with
          | false => rfl
          | true => rw [(pair.1 u hu).1 j e] at hj; contradiction
        exact ⟨j,hj,g,fun y => by simp [hg,change,d]⟩)
      (fun y k => List.mem_filter.mpr ⟨cover _ (.inr ⟨y,k,rfl⟩),by
        simp [p,hf,change,hi,same y k]⟩)
    have c := Sparse.partition l p
    rw [List.length_cons,Nat.pow_succ]
    omega

theorem cap (ts : List (Test ι)) (ss : List (ι → Bool)) (x : ι → Bool)
    (l : List (ι → Bool)) (M : Nat)
    (pair : ss.Pairwise (apart ts)) (active : ∀ s ∈ ss, ∃ i, s i = true)
    (single : ∀ s ∈ ss, keep ts x (change s x))
    (cover : ∀ y, keep ts x y → y ∈ l) (small : l.length ≤ 2^M) :
    ss.length ≤ M := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  refine Nat.le_trans (many ts ss x l id pair ?_ (fun y k =>
    cover y (preserves ts ss x y k pair single))) small
  intro s h
  obtain ⟨i,hi⟩ := active s h
  exact ⟨i,hi,fun z => z i,fun _ => rfl⟩

end Sparse.Switch
#print axioms Sparse.Switch.fixed
#print axioms Sparse.Switch.preserves
#print axioms Sparse.Switch.many
#print axioms Sparse.Switch.cap
