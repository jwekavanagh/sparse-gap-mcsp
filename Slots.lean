import Pack

namespace Sparse.Pack
open Sparse.Elim
variable {α : Type} {m w : Nat}

def spike (i : Fin m) : Source m w → Nat
  | .inl j => if i=j then 1 else 0
  | .inr _ => 0

def onlyRaw : Source m w → Nat
  | .inl _ => 1
  | .inr _ => 0

def onlyWitness : Source m w → Nat
  | .inr (.inl _) => 1
  | _ => 0

def reads (t : Chain (Source m w)) (i : Fin m) := load t (spike i)

def used (t : Chain (Source m w)) := (List.finRange m).filter (fun i => 0 < reads t i)
def once (t : Chain (Source m w)) := (List.finRange m).filter (fun i => reads t i = 1)
def twice (t : Chain (Source m w)) := (List.finRange m).filter (fun i => reads t i = 2)
def excess (t : Chain (Source m w)) := ((List.finRange m).map (fun i => reads t i - 2)).sum
def supply (t : Chain (Source m w)) := surplus t + load t onlyWitness

theorem weightMono (a : Expr α) {u v : α → Nat} (h : ∀ i, u i ≤ v i) :
    weight u a ≤ weight v a := by
  induction a <;> simp only [weight] <;> first | apply h | omega

theorem loadMono (t : Chain α) {u v : α → Nat} (h : ∀ i, u i ≤ v i) :
    load t u ≤ load t v := by
  induction t with
  | out a => exact weightMono a h
  | letE a t ih =>
    apply Nat.add_le_add (weightMono a h)
    apply ih
    rintro (_|i)
    · exact Nat.le_refl _
    · exact h i

theorem bySource (t : Chain (Source m w)) (s : List (Fin m)) :
    load t (fun j => (s.map (fun i => spike i j)).sum) = (s.map (reads t)).sum := by
  induction s with
  | nil => exact zeroLoad t
  | cons i s ih => simp only [List.map_cons,List.sum_cons,loadAdd,ih,reads]

theorem spikeSum (s : List (Fin m)) (h : s.Nodup) (j : Fin m) :
    (s.map (fun i => spike (w:=w) i (.inl j))).sum = if j ∈ s then 1 else 0 := by
  induction s with
  | nil => simp
  | cons i s ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.sum_cons,ih b]
    by_cases e : i = j
    · subst i; simp [spike,a]
    · simp [spike,e,Ne.symm e]

theorem sumRaw (t : Chain (Source m w)) :
    ((List.finRange m).map (reads t)).sum = load t onlyRaw := by
  rw [← bySource]
  apply congrArg (load t)
  funext j
  cases j with
  | inl j => rw [spikeSum _ (List.nodup_finRange m)]; simp [onlyRaw]
  | inr b =>
    suffices ∀ l : List (Fin m), (l.map (fun i => spike (w:=w) i (.inr b))).sum = 0 from this _
    intro l
    induction l <;> simp_all [spike]

theorem classify (t : Chain (Source m w)) :
    (used t).length ≤ (once t).length + (twice t).length + excess t ∧
    2*(used t).length + excess t = load t onlyRaw + (once t).length := by
  rw [← sumRaw]
  unfold used once twice excess
  generalize List.finRange m = l
  induction l with
  | nil => exact ⟨Nat.le_refl _,rfl⟩
  | cons i s ih =>
    simp only [List.filter_cons,List.map_cons,List.sum_cons]
    split <;> split <;> split <;> simp only [List.length_cons,decide_eq_true_eq] at * <;>
      constructor <;> omega

theorem projected (t : Chain (Source m w)) (x y : Fin m → Bool)
    (h : ∀ i ∈ used t, x i = y i) (z : Fin w → Bool) :
    eval t (feed x z) = eval t (feed y z) := by
  let s := (List.finRange m).filter (fun i => reads t i = 0)
  have d : (s.map (reads t)).sum = 0 := by
    have all : ∀ i ∈ s, reads t i = 0 := fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2
    suffices ∀ u : List (Fin m), (∀ i ∈ u, reads t i = 0) → (u.map (reads t)).sum = 0 from
      this s all
    intro u
    induction u with
    | nil => simp
    | cons i u ih =>
      intro a
      simp only [List.map_cons,List.sum_cons,a i (by simp),
        ih (fun j hj => a j (by simp [hj])),Nat.add_zero]
  apply loadAgree t _ _ _ ((bySource t s).trans d)
  rintro (i|b) hi
  · have nd : s.Nodup := (List.nodup_finRange m).filter _
    rw [spikeSum s nd] at hi
    have e : reads t i ≠ 0 := by
      intro eq
      have mem : i ∈ s := List.mem_filter.mpr ⟨List.mem_finRange i,by simp [eq]⟩
      simp [mem] at hi
    exact h i (List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true (by omega)⟩)
  · cases b <;> rfl

theorem usedBound (t : Chain (Source m w)) (x : Fin m → Bool) (h : Accept (eval t) x)
    (catalog : List (Fin m → Bool)) (M : Nat)
    (cover : ∀ y, Accept (eval t) y → y ∈ catalog) (small : catalog.length ≤ 2^M) :
    m ≤ (used t).length+M := by
  obtain ⟨z,k⟩ := h
  apply Classical.byContradiction
  intro ne
  have v := volume (M+1) (used t) x catalog (by omega)
    (fun y e => cover y ⟨z,(projected t x y e z).symm.trans k⟩)
  have pos : 0 < 2^M := Nat.pow_pos (by decide)
  rw [Nat.pow_succ] at v
  omega

/-- Input and slot inequalities (1) for existential projection, including
finite losses. Shared gates are charged by actual excess fanout in t. -/
theorem firstForest {g : Nat} {f : (Source m w → Bool) → Bool}
    (c : Circuit _ g f) (x : Fin m → Bool) (h : Accept f x)
    (catalog : List (Fin m → Bool)) (M : Nat)
    (cover : ∀ y, Accept f y → y ∈ catalog) (small : catalog.length ≤ 2^M)
    (K : Nat) (p : 0 < K) :
    ∃ t : Chain (Source m w), eval t = f ∧ Packed K t ∧ size t ≤ g ∧ cuts t*K ≤ g ∧
      m ≤ (once t).length + (twice t).length + excess t + M ∧
      2*m + supply t + excess t ≤ g + (once t).length + 2*M + 1 := by
  obtain ⟨t,e,a,b,d,j⟩ := boundedForest c K p
  subst f
  have u := usedBound t x h catalog M cover small
  obtain ⟨k,l⟩ := classify t
  have v : load t onlyRaw + load t onlyWitness ≤ load t (fun _ => 1) := by
    rw [← loadAdd]
    apply loadMono
    rintro (i|(_|_)) <;> simp [onlyRaw,onlyWitness]
  exact ⟨t,rfl,a,b,d,by omega,by unfold supply;omega⟩

end Sparse.Pack
#print axioms Sparse.Pack.weightMono
#print axioms Sparse.Pack.loadMono
#print axioms Sparse.Pack.bySource
#print axioms Sparse.Pack.spikeSum
#print axioms Sparse.Pack.sumRaw
#print axioms Sparse.Pack.classify
#print axioms Sparse.Pack.projected
#print axioms Sparse.Pack.usedBound
#print axioms Sparse.Pack.firstForest
