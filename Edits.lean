import LocalLaw

namespace Sparse.Name
open Sparse.Affine
variable {n K B : Nat} {α : Type}

def affected (c : Charge n K B) (i : Fin n) := decide (i ∈ c.sites)
def edits (c : Charge n K B) (s : List (Fin n)) := (s.filter (affected c)).length
def count (cs : List (Charge n K B)) (s : List (Fin n)) :=
  (cs.map fun c => edits c s).sum

theorem exactLocal (c : Charge n K B) (x y : Vec n) (s : List (Fin n))
    (agree : ∀ i, i ∉ s → x i = y i) (z : edits c s = 0) :
    c.cost x = c.cost y ∧ avg c x = avg c y := by
  have h : ∀ i ∈ c.sites, x i = y i := by
    intro i hi
    apply agree
    intro k
    have a : 0 < edits c s :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨k,by simp [affected,hi]⟩)
    omega
  have m := varyLocal _ c.resampled _ c.locality x y h
  exact ⟨c.locality x y h,congrArg (fun b => 2^(K-c.resampled.length)*b) m⟩

theorem avgBound (c : Charge n K B) (x : Vec n) : avg c x ≤ 2^K*B := by
  have h := Nat.mul_le_mul_left (2^(K-c.resampled.length))
    (varyBound c.resampled c.cost B c.bounded x)
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel c.count] at h
  exact h

theorem localEdit (c : Charge n K B) (x y : Vec n) (s : List (Fin n))
    (agree : ∀ i, i ∉ s → x i = y i) :
    c.cost x ≤ c.cost y + B*edits c s ∧ avg c x ≤ avg c y + 2^K*B*edits c s := by
  by_cases h : edits c s = 0
  · obtain ⟨a,b⟩ := exactLocal c x y s agree h
    simp [a,b,h]
  have w : 1 ≤ edits c s := by omega
  have a := Nat.mul_le_mul_left B w
  have b := Nat.mul_le_mul_left (2^K*B) w
  have u := c.bounded x
  have v := avgBound c x
  omega

theorem allEdits (cs : List (Charge n K B)) (x y : Vec n) (s : List (Fin n))
    (agree : ∀ i, i ∉ s → x i = y i) :
    total cs x ≤ total cs y + B*count cs s ∧
    average cs x ≤ average cs y + 2^K*B*count cs s := by
  unfold total average count
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have := localEdit c x y s agree
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega

theorem increment (cs : List (Charge n K B)) (i : Fin n) (s : List (Fin n)) :
    count cs (i::s) = (cs.filter fun c => affected c i).length + count cs s := by
  unfold count edits
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.filter_cons] at ih
    cases h : affected c i <;> simp only [List.filter_cons,h,↓reduceIte,Bool.false_eq_true,
      List.length_cons,List.map_cons,List.sum_cons] <;> omega

theorem boundedEdits (cs : List (Charge n K B)) (s : List (Fin n)) (D : Nat)
    (inc : ∀ i ∈ s, (cs.filter fun c => affected c i).length ≤ D) :
    count cs s ≤ D*s.length := by
  induction s with
  | nil =>
    unfold count edits
    induction cs <;> simp_all
  | cons i s ih =>
    rw [List.forall_mem_cons] at inc
    rw [increment,List.length_cons,Nat.mul_succ]
    have := ih inc.2
    omega

theorem compared {p : Law (Vec n)} {q : Law α} {raw : α → Vec n} {e : Nat}
    (hp : Fair p) (law : Close p q raw K e) (cs : List (Charge n K B))
    (actual : α → Vec n) (changes : α → List (Fin n)) (D : Nat)
    (agree : ∀ a i, i ∉ changes a → actual a i = raw a i)
    (inc : ∀ a, ∀ i ∈ changes a, (cs.filter fun c => affected c i).length ≤ D) :
    2^K*q.M (fun a => total cs (actual a)) ≤ q.M (fun a => average cs (actual a)) +
      2^K*(cs.length*(2*B*e) + 2*(B*(D*q.M (fun a => (changes a).length)))) := by
  have u := q.mono (fun a => total cs (actual a))
    (fun a => total cs (raw a) + B*(D*(changes a).length)) (fun a =>
      Nat.le_trans (allEdits cs _ _ _ (agree a)).1
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (boundedEdits _ _ _ (inc a))) _))
  have v := q.mono (fun a => average cs (raw a))
    (fun a => average cs (actual a) + 2^K*B*(D*(changes a).length)) (fun a =>
      Nat.le_trans (allEdits cs _ _ _ (fun i h => (agree a i h).symm)).2
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (boundedEdits _ _ _ (inc a))) _))
  simp only [q.add,leftScale,Nat.mul_assoc] at u v
  have a := Nat.mul_le_mul_left (2^K) u
  rw [Nat.mul_add] at a
  have b := summed hp law cs
  rw [Nat.mul_add (2^K),Nat.mul_left_comm (2^K) 2]
  omega

theorem centerMean {p : Law (Vec n)} (hp : Fair p) (c : Charge n K B) :
    p.M (avg c) = 2^K * p.M c.cost := by
  unfold avg
  rw [leftScale,resample p hp,Nat.mul_comm (p.M c.cost),← Nat.mul_assoc,← Nat.pow_add,
    Nat.sub_add_cancel c.count]

theorem upper {p : Law (Vec n)} {q : Law α} {raw : α → Vec n} {e : Nat}
    (hp : Fair p) (law : Close p q raw K e) (cs : List (Charge n K B)) :
    q.M (fun a => average cs (raw a)) ≤ 2^K*(p.M (total cs) + cs.length*(B*e)) := by
  induction cs with
  | nil => simp [average,constM]
  | cons c cs ih =>
    have t := (integral law c.sites c.size (avg c)
      (fun x y h => congrArg (fun b => 2^(K-c.resampled.length)*b)
        (varyLocal _ _ _ c.locality x y h)) _ (avgBound c)).2
    rw [centerMean hp,Nat.mul_assoc _ B e] at t
    have a : total (c::cs) = fun x => c.cost x + total cs x := by
      funext x; simp [total]
    have b : average (c::cs) = fun x => avg c x + average cs x := by
      funext x; simp [average]
    rw [a,b,q.add,p.add,List.length_cons,Nat.succ_mul]
    simp only [Nat.mul_add] at ih ⊢
    omega

theorem upperEdited {p : Law (Vec n)} {q : Law α} {raw : α → Vec n} {e : Nat}
    (hp : Fair p) (law : Close p q raw K e) (cs : List (Charge n K B))
    (actual : α → Vec n) (changes : α → List (Fin n)) (D : Nat)
    (agree : ∀ a i, i ∉ changes a → actual a i = raw a i)
    (inc : ∀ a, ∀ i ∈ changes a, (cs.filter fun c => affected c i).length ≤ D) :
    q.M (fun a => average cs (actual a)) ≤
      2^K*(p.M (total cs) + cs.length*(B*e) + B*(D*q.M (fun a => (changes a).length))) := by
  have v := q.mono (fun a => average cs (actual a))
    (fun a => average cs (raw a) + 2^K*B*(D*(changes a).length)) (fun a =>
      Nat.le_trans (allEdits cs _ _ _ (agree a)).2
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (boundedEdits _ _ _ (inc a))) _))
  simp only [q.add,leftScale,Nat.mul_assoc] at v
  rw [Nat.mul_add]
  exact Nat.le_trans v (Nat.add_le_add (upper hp law cs) (Nat.le_refl _))

end Sparse.Name
#print axioms Sparse.Name.exactLocal
#print axioms Sparse.Name.avgBound
#print axioms Sparse.Name.localEdit
#print axioms Sparse.Name.allEdits
#print axioms Sparse.Name.increment
#print axioms Sparse.Name.boundedEdits
#print axioms Sparse.Name.compared
#print axioms Sparse.Name.centerMean
#print axioms Sparse.Name.upper
#print axioms Sparse.Name.upperEdited
