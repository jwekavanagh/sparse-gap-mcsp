import Init

namespace Sparse.Groups
variable {α β : Type}

/-- Multiplicity of each parameter in an output may exceed one. -/
def count (use : β → α → Nat) (i : β) (xs : List α) :=
  (xs.map (use i)).sum

def linked (use : β → α → Nat) (bs : List β) (xs : List α) (y : α) :=
  ∃ i ∈ bs, 0 < count use i xs ∧ 0 < use i y

def separate (use : β → α → Nat) (bs : List β) (xs ys : List α) :=
  ∀ y ∈ ys, ¬linked use bs xs y

def charge (use : β → α → Nat) (price : Nat → Nat) (bs : List β) (xs : List α) :=
  (bs.map fun i => price (count use i xs)).sum

def excess (k : Nat) := k-1
def fee (k : Nat) := if k = 0 then 0 else max 1 (k-1)
def active (k : Nat) := if k = 0 then 0 else 1

theorem sumPerm {a b : List Nat} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem permute {xs ys : List α} (h : xs.Perm ys) (use : β → α → Nat)
    (price : Nat → Nat) (bs : List β) :
    charge use price bs xs = charge use price bs ys := by
  have e (i : β) : count use i xs = count use i ys := sumPerm (h.map (use i))
  simp only [charge,e]

theorem addCharge (use : β → α → Nat) (bs : List β) (xs ys : List α)
    (h : separate use bs xs ys) :
    charge use fee bs (xs++ys) = charge use fee bs xs + charge use fee bs ys := by
  induction bs with
  | nil => rfl
  | cons i bs ih =>
    have u := ih (fun y hy a => by
      obtain ⟨j,hj,b,c⟩ := a
      exact h y hy ⟨j,List.mem_cons_of_mem _ hj,b,c⟩)
    have a : count use i xs = 0 ∨ count use i ys = 0 := by
      by_cases e : count use i xs = 0
      · exact .inl e
      right
      have z : ∀ y ∈ ys, use i y = 0 := by
        intro y hy
        exact Nat.eq_zero_of_not_pos (fun p => h y hy ⟨i,by simp,by omega,p⟩)
      clear h u ih
      unfold count
      induction ys with
      | nil => rfl
      | cons y ys ih =>
        rw [List.forall_mem_cons] at z
        rw [List.map_cons,List.sum_cons,z.1,ih z.2,Nat.zero_add]
    have b : count use i (xs++ys) = count use i xs + count use i ys := by
      simp [count,List.sum_append]
    unfold charge at u ⊢
    simp only [List.map_cons,List.sum_cons,b]
    rcases a with a | a <;> simp only [a,Nat.zero_add,Nat.add_zero] <;>
      have z : fee 0 = 0 := rfl <;> omega

theorem gain (use : β → α → Nat) (bs : List β) (xs : List α) (y : α) :
    charge use excess bs xs ≤ charge use excess bs (y::xs) ∧
    (linked use bs xs y → charge use excess bs xs < charge use excess bs (y::xs)) := by
  induction bs with
  | nil => simp [charge,linked]
  | cons i bs ih =>
    have a : count use i (y::xs) = use i y + count use i xs := rfl
    unfold charge at *
    simp only [List.map_cons,List.sum_cons,a]
    have b : excess (count use i xs) ≤ excess (use i y + count use i xs) := by
      unfold excess; omega
    refine ⟨by omega,?_⟩
    rintro ⟨j,hj,h,k⟩
    rcases List.mem_cons.mp hj with rfl | m
    · have : excess (count use j xs) < excess (use j y + count use j xs) := by
        unfold excess; omega
      omega
    · have := ih.2 ⟨j,m,h,k⟩
      omega

theorem grow (use : β → α → Nat) (bs : List β) (xs ys : List α)
    (u : xs.length ≤ charge use excess bs xs + 1) (v : 0 < xs.length) :
    ∃ a b, (xs++ys).Perm (a++b) ∧ 0 < a.length ∧
      a.length ≤ charge use excess bs a + 1 ∧ separate use bs a b := by
  classical
  by_cases e : separate use bs xs ys
  · exact ⟨xs,ys,.refl _,v,u,e⟩
  unfold separate at e
  obtain ⟨y,h⟩ := Classical.not_forall.mp e
  have mem : y ∈ ys := Classical.byContradiction fun n => h (fun m => False.elim (n m))
  have k : linked use bs xs y := Classical.byContradiction fun n => h (fun _ => n)
  obtain ⟨a,b,rfl⟩ := List.append_of_mem mem
  have t := (gain use bs xs y).2 k
  obtain ⟨p,q,w,z,j,d⟩ := grow use bs (y::xs) (a++b) (by simp; omega) (by simp)
  refine ⟨p,q,?_,z,j,d⟩
  apply List.Perm.trans _ w
  rw [List.cons_append,← List.append_assoc,← List.append_assoc]
  exact List.perm_middle
termination_by ys.length
decreasing_by subst_vars; simp

theorem rates (use : β → α → Nat) (bs : List β) (xs : List α) :
    charge use excess bs xs ≤ charge use fee bs xs ∧
    charge use active bs xs ≤ charge use fee bs xs := by
  unfold charge
  induction bs with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons i bs ih =>
    simp only [List.map_cons,List.sum_cons]
    have p (k : Nat) : excess k ≤ fee k ∧ active k ≤ fee k := by
      unfold excess fee active; split <;> omega
    have := p (count use i xs)
    omega

theorem combine (use : β → α → Nat) (bs : List β) (xs : List α)
    (cost : α → Nat) (unit : Nat) (split : ∀ a b, xs.Perm (a++b) →
      a.length ≤ charge use excess bs a + 1 → charge use fee bs a < a.length → a.length * unit ≤
        charge use fee bs a * unit + (a.map cost).sum) :
    xs.length * unit ≤ charge use fee bs xs * unit + (xs.map cost).sum := by
  cases xs with
  | nil => simp
  | cons x xs =>
    obtain ⟨a,b,p,ha,u,d⟩ := grow use bs [x] xs (by simp) (by simp)
    change (x::xs).Perm (a++b) at p
    have l := p.length_eq
    rw [List.length_append,List.length_cons] at l
    have h : a.length * unit ≤ charge use fee bs a * unit + (a.map cost).sum := by
      by_cases k : charge use fee bs a < a.length
      · exact split a b p u k
      · exact Nat.le_trans (Nat.mul_le_mul_right unit (Nat.le_of_not_gt k)) (Nat.le_add_right _ _)
    have q := combine use bs b cost unit (by
      intro v w e
      apply split v (a++w)
      apply p.trans
      exact (List.Perm.append_left _ e).trans (List.perm_append_comm_assoc a v w))
    rw [p.length_eq,permute p,addCharge _ _ _ _ d,sumPerm (p.map cost),
      List.map_append,List.sum_append,List.length_append,Nat.add_mul,Nat.add_mul]
    omega
termination_by xs.length
decreasing_by simp_all only [List.length_cons,List.length_append]; omega

theorem account (use : β → α → Nat) (bs : List β) (xs : List α)
    (err : α → Nat) (K mass : Nat)
    (rare : ∀ a b, xs.Perm (a++b) → a.length ≤ K →
      charge use active bs a < a.length → mass ≤ 4 * (a.map err).sum) :
    xs.length * ((K+1)*mass) ≤ charge use fee bs xs * ((K+1)*mass) +
      xs.length * mass + (K+1)*(4*(xs.map err).sum) := by
  let cost := fun i => mass+(K+1)*(4*err i)
  have identity (t : List α) : (t.map cost).sum =
      t.length*mass + (K+1)*(4*(t.map err).sum) := by
    induction t with
    | nil => simp
    | cons i t ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,List.length_cons,
        Nat.succ_mul t.length,Nat.mul_add 4,Nat.mul_add (K+1)]
      unfold cost; omega
  rw [Nat.add_assoc,← identity]
  apply combine
  intro a b h small low
  have r := rates use bs a
  have z : a.length = charge use fee bs a + 1 := by omega
  rw [identity,z,Nat.succ_mul (charge use fee bs a)]
  by_cases k : a.length ≤ K
  · have u := Nat.mul_le_mul_left (K+1) (rare a b h k (by omega))
    omega
  · have u := Nat.mul_le_mul_right mass (show K+1 ≤ charge use fee bs a + 1 by omega)
    omega

end Sparse.Groups
#print axioms Sparse.Groups.sumPerm
#print axioms Sparse.Groups.permute
#print axioms Sparse.Groups.addCharge
#print axioms Sparse.Groups.gain
#print axioms Sparse.Groups.grow
#print axioms Sparse.Groups.rates
#print axioms Sparse.Groups.combine
#print axioms Sparse.Groups.account
