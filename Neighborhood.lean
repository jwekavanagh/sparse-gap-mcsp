import Greedy
import Bridge

namespace Sparse.Neighborhood
open Sparse.Affine Sparse.Switch
variable {n j K : Nat} {α β : Type}

structure Board (n j K : Nat) where
  sites : Fin j → List (Fin n)
  out : Fin j → Fn n
  loc : ∀ c, Local (sites c) (out c)
  ord : Fin n → Bool
  width : ∀ c, (sites c).length ≤ K
  twice : ∀ i, ord i = true →
    ((List.finRange j).filter fun c => decide (i ∈ sites c)).length ≤ 2

def readers (b : Board n j K) (i : Fin n) :=
  (List.finRange j).filter fun c => decide (i ∈ b.sites c)

theorem sees (b : Board n j K) (i : Fin n) (c : Fin j) :
    c ∈ readers b i ↔ i ∈ b.sites c := by simp [readers]

theorem flat (l : List α) (f : α → List β) (k : Nat) (h : ∀ x ∈ l, (f x).length ≤ k) :
    (l.flatMap f).length ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih h.2) h.1

def near (b : Board n j K) (c : Fin j) :=
  c :: ((b.sites c).filter b.ord).flatMap (readers b)

def radius (K : Nat) := K*2+1

theorem narrow (b : Board n j K) (c : Fin j) : (near b c).length ≤ radius K := by
  unfold near radius
  rw [List.length_cons]
  apply Nat.succ_le_succ
  exact Nat.le_trans (flat _ _ 2 (fun i hi => b.twice i (List.mem_filter.mp hi).2))
    (Nat.mul_le_mul_right 2 (Nat.le_trans (List.length_filter_le _ _) (b.width c)))

theorem adjacent (b : Board n j K) (c d : Fin j) :
    d ∈ near b c ↔ d = c ∨ ∃ i ∈ b.sites c, b.ord i = true ∧ i ∈ b.sites d := by
  simp only [near,List.mem_cons,List.mem_flatMap,List.mem_filter,sees,and_assoc]

theorem symm (b : Board n j K) {c d : Fin j} (h : d ∈ near b c) : c ∈ near b d := by
  rw [adjacent] at h ⊢
  rcases h with rfl|⟨i,a,e,u⟩
  · exact .inl rfl
  exact .inr ⟨i,u,e,a⟩

def patch (b : Board n j K) (c : Fin j) := (near b c).flatMap b.sites
def meet (b : Board n j K) (c d : Fin j) := decide (c ∈ (near b d).flatMap (near b))

theorem conflict (b : Board n j K) (c d : Fin j) :
    meet b c d = true ↔ ∃ a ∈ near b d, a ∈ near b c := by
  simp only [meet,decide_eq_true_eq,List.mem_flatMap]
  exact exists_congr fun _ => and_congr_right fun _ => ⟨symm b,symm b⟩

theorem reflexive (b : Board n j K) (c : Fin j) : meet b c c = true :=
  (conflict _ _ _).mpr ⟨c,by simp [near]⟩

theorem degree (b : Board n j K) (xs : List (Fin j)) (nd : xs.Nodup) (d : Fin j) :
    (xs.filter fun c => meet b c d).length ≤ radius K * radius K := by
  apply Nat.le_trans (List.Nodup.length_le_of_subset (nd.filter _) (l₂ := (near b d).flatMap (near b)) ?_)
  · exact Nat.le_trans (flat _ _ _ (fun c _ => narrow b c)) (Nat.mul_le_mul_right _ (narrow b d))
  · intro c hc; exact of_decide_eq_true (List.mem_filter.mp hc).2

theorem patchSize (b : Board n j K) (c : Fin j) : (patch b c).length ≤ radius K*K :=
  Nat.le_trans (flat _ _ K (fun d _ => b.width d)) (Nat.mul_le_mul_right K (narrow b c))

def capable (b : Board n j K) (c : Fin j) (x : Vec n) (i : Fin n) :=
  i ∈ b.sites c ∧ b.ord i = true ∧ ∀ d, d ≠ c → delta (b.out d) x i = 0

def Bad (b : Board n j K) (c : Fin j) :=
  ∃ x i k, i ≠ k ∧ capable b c x i ∧ capable b c x k

def allowed (b : Board n j K) (c : Fin j) (s : Vec n) :=
  ∀ i, s i = true → i ∈ b.sites c ∧ b.ord i = true

def fires (b : Board n j K) (c : Fin j) (a : Vec n) :=
  ∀ v : Vec n, (∀ i ∈ patch b c, v i = a i) → ∀ h : Fin j → Bool, ∃ s : Vec n,
    allowed b c s ∧ (∃ i, s i = true) ∧ ∀ d, b.out d (change s v) (h d) = b.out d v (h d)

theorem trigger (b : Board n j K) (c : Fin j) (bad : Bad b c) : ∃ a, fires b c a := by
  obtain ⟨x,i,k,ne,hi,hk⟩ := bad
  let rem := (near b c).filter fun d => d != c
  have u (d) (hd : d ∈ rem) : d ∈ near b c ∧ d ≠ c := by simpa [rem] using hd
  have l (d) (hd : d ∈ near b c) : Local (patch b c) (b.out d) :=
    fun v w eq => b.loc d v w (fun r hr => eq r (List.mem_flatMap.mpr ⟨d,hd,hr⟩))
  obtain ⟨a,ha⟩ := pattern (b.out c) (rem.map b.out) x i k ne (by
    intro f hf
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hf
    exact ⟨hi.2.2 d (u d hd).2,hk.2.2 d (u d hd).2⟩) (patch b c) (by
    intro f hf
    rcases List.mem_cons.mp hf with rfl|m
    · exact l c (by simp [near])
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp m
    exact l d (u d hd).1)
  refine ⟨a,fun v hv h => ?_⟩
  obtain ⟨s,on,off,ec,er⟩ := ha v hv (h c)
  have can : allowed b c s := by
    intro r hr
    by_cases a : r = i
    · subst r;exact ⟨hi.1,hi.2.1⟩
    by_cases z : r = k
    · subst r;exact ⟨hk.1,hk.2.1⟩
    rw [off r a z] at hr;contradiction
  refine ⟨s,can,on,fun d => ?_⟩
  by_cases t : d = c
  · subst d;exact ec
  by_cases e : d ∈ near b c
  · exact congrFun (er _ (List.mem_map_of_mem (f:=b.out) (show d ∈ rem by simp [rem,e,t]))) _
  apply congrFun
  apply b.loc
  intro r hr
  have z : s r = false := by
    cases g : s r with
    | false => rfl
    | true =>
      have y := can r g
      exact False.elim (e ((adjacent _ _ _).mpr (.inr ⟨r,y.1,y.2,hr⟩)))
  simp [change,z]

end Sparse.Neighborhood
#print axioms Sparse.Neighborhood.sees
#print axioms Sparse.Neighborhood.flat
#print axioms Sparse.Neighborhood.narrow
#print axioms Sparse.Neighborhood.adjacent
#print axioms Sparse.Neighborhood.symm
#print axioms Sparse.Neighborhood.conflict
#print axioms Sparse.Neighborhood.reflexive
#print axioms Sparse.Neighborhood.degree
#print axioms Sparse.Neighborhood.patchSize
#print axioms Sparse.Neighborhood.trigger
