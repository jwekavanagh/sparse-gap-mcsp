import Threshold

namespace Sparse.Inner

inductive Unsigned : (α : Type) → Nat → ((α → Bool) → Bool) → Prop
  | out {α} (i : α) : Unsigned α 0 (fun x => x i)
  | gate {α g f} (i j : α) (p : Bool → Bool → Bool)
      (tail : Unsigned (Option α) g f) :
      Unsigned α (g+1) (fun x => f (extend x (p (x i) (x j))))

variable {α β γ : Type}

def Small {n} (s : Nat) (t : Table n) :=
  ∃ g ≤ s, ∃ f : (Sum (Fin n) Bool → Bool) → Bool,
    Unsigned _ g f ∧ ∀ x, t x = f (Sum.elim x id)

theorem relax {g f} (c : Unsigned α g f) : Circuit α g f := by
  induction c with
  | out i => exact .out i id
  | gate i j p _ ih => exact .gate i j p ih

theorem impliesCheap {n s} {t : Table n} (h : Small s t) : Cheap s t := by
  obtain ⟨g,b,f,c,e⟩ := h
  exact ⟨g,b,f,relax c,e⟩

theorem dummy (k : Nat) (i : α) : Unsigned α k (fun x => x i) := by
  induction k generalizing α with
  | zero => exact .out i
  | succ k ih => exact .gate i i (fun a _ => a) (ih (some i))

theorem pad {g f} (c : Unsigned α g f) (k : Nat) : Unsigned α (g+k) f := by
  induction c with
  | out i =>
    rw [Nat.zero_add]
    exact dummy k i
  | gate i j p _ ih =>
    rw [Nat.succ_add]
    exact .gate i j p ih

def cross (xs : List α) (ys : List β) (f : α → β → γ) :=
  xs.flatMap fun x => ys.map (f x)

theorem lengthCross (xs : List α) (ys : List β) (f : α → β → γ) :
    (cross xs ys f).length = xs.length * ys.length := by
  unfold cross
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
    omega

theorem member (xs : List α) (ys : List β) (f : α → β → γ) (x : α) (y : β)
    (hx : x ∈ xs) (hy : y ∈ ys) : f x y ∈ cross xs ys f :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem hy⟩

def rows := cross [false,true] [false,true] (fun a b (i : Bool) => if i then b else a)
def masks := cross rows rows (fun a b (i : Bool) => if i then b else a)

theorem rowMem (g : Bool → Bool) : g ∈ rows := by
  have h := member [false,true] [false,true] (fun a b (i : Bool) => if i then b else a)
    (g false) (g true) (by cases g false <;> simp) (by cases g true <;> simp)
  have e : (fun i : Bool => if i then g true else g false) = g := by funext i; cases i <;> rfl
  rw [e] at h
  exact h

theorem maskMem (p : Bool → Bool → Bool) : p ∈ masks := by
  have h := member rows rows (fun a b (i : Bool) => if i then b else a)
    (p false) (p true) (rowMem _) (rowMem _)
  have e : (fun i : Bool => if i then p true else p false) = p := by funext i; cases i <;> rfl
  rw [e] at h
  exact h

def bank {α : Type} (xs : List α) : Nat → List ((α → Bool) → Bool)
  | 0 => xs.map (fun i x => x i)
  | k+1 => cross (cross xs xs Prod.mk)
      (cross masks (bank (none :: xs.map some) k) Prod.mk)
      (fun a b x => b.2 (extend x (b.1 (x a.1) (x a.2))))

theorem exhaustive {g f} (c : Unsigned α g f) (xs : List α) (h : ∀ i, i ∈ xs) :
    f ∈ bank xs g := by
  induction c with
  | out i => rw [bank]; exact List.mem_map_of_mem (h i)
  | gate i j p k ih =>
    have u := ih (none :: xs.map some) (by
      rintro (_|i)
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (h i)))
    rw [bank]
    exact member _ _ _ (i,j) (p,_) (member _ _ _ _ _ (h i) (h j))
      (member _ _ _ _ _ (maskMem p) u)

theorem capacity (g : Nat) (xs : List α) (a : Nat) (wide : xs.length+g ≤ a) :
    (bank xs g).length ≤ a * (16*a^2)^g := by
  induction g generalizing α with
  | zero => simpa [bank] using wide
  | succ g ih =>
    have b := ih (none :: xs.map some) (by simp; omega)
    rw [bank,lengthCross,lengthCross,lengthCross,show masks.length = 16 by rfl,Nat.pow_succ]
    have z : xs.length ≤ a := by omega
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul z z) (Nat.mul_le_mul_left 16 b))
    rw [← Nat.mul_assoc a, Nat.mul_comm (a * (16*a^2)^g), ← Nat.mul_assoc,
      Nat.pow_two]
    exact Nat.le_of_eq (by ac_rfl)

theorem legal (g : Nat) (xs : List α) (f : (α → Bool) → Bool) (h : f ∈ bank xs g) :
    Unsigned α g f := by
  induction g generalizing α with
  | zero =>
    rw [bank] at h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact .out i
  | succ g ih =>
    rw [bank] at h
    obtain ⟨ij,e,u⟩ := List.mem_flatMap.mp h
    obtain ⟨pf,hpf,rfl⟩ := List.mem_map.mp u
    obtain ⟨p,_,k⟩ := List.mem_flatMap.mp hpf
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp k
    exact .gate ij.1 ij.2 p (ih _ b hb)

def sources (n : Nat) : List (Sum (Fin n) Bool) :=
  (List.finRange n).map Sum.inl ++ [.inr false,.inr true]

theorem allSources (n : Nat) (i : Sum (Fin n) Bool) : i ∈ sources n := by
  rcases i with j | (_|_) <;> simp [sources]

def catalog (n s : Nat) : List (Table n) :=
  (bank (sources n) s).map (fun f x => f (Sum.elim x id))

theorem exactCatalog (n s : Nat) (t : Table n) : t ∈ catalog n s ↔ Small s t := by
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    exact ⟨s,Nat.le_refl _,f,legal _ _ _ hf,fun _ => rfl⟩
  · rintro ⟨g,b,f,c,h⟩
    have z := pad c (s-g)
    rw [Nat.add_sub_of_le b] at z
    exact List.mem_map.mpr ⟨f,exhaustive z _ (allSources n),(funext h).symm⟩

def bits (s h : Nat) := h + (4 + h*2)*s

theorem logSize (n s h : Nat) (room : n+s+2 ≤ 2^h) :
    (catalog n s).length ≤ 2^bits s h := by
  rw [catalog,List.length_map,bits,Nat.pow_add,Nat.pow_mul,Nat.pow_add,Nat.pow_mul]
  exact capacity s _ (2^h) (by simp [sources]; omega)

end Sparse.Inner
#print axioms Sparse.Inner.relax
#print axioms Sparse.Inner.impliesCheap
#print axioms Sparse.Inner.dummy
#print axioms Sparse.Inner.pad
#print axioms Sparse.Inner.lengthCross
#print axioms Sparse.Inner.member
#print axioms Sparse.Inner.rowMem
#print axioms Sparse.Inner.maskMem
#print axioms Sparse.Inner.exhaustive
#print axioms Sparse.Inner.capacity
#print axioms Sparse.Inner.legal
#print axioms Sparse.Inner.allSources
#print axioms Sparse.Inner.exactCatalog
#print axioms Sparse.Inner.logSize
