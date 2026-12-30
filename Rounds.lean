import Uniform

namespace Sparse.Name
open Sparse.Affine
variable {n : Nat} {α : Type}

structure Round (n K : Nat) where
  keys : List (Fin n)
  distinct : keys.Nodup
  offset : Fin n → Vec n → Bool
  sites : Fin n → List (Fin n)
  small : ∀ i ∈ keys, (sites i).length ≤ K
  reads : ∀ i ∈ keys, Local (sites i) (offset i)
  fresh : ∀ i ∈ keys, ∀ j ∈ keys, j ∉ sites i

variable {K : Nat}

def batch (r : Round n K) (s : List (Fin n)) (x : Vec n) : Vec n :=
  fun i => if i ∈ s then x i ^^ r.offset i x else x i

def entry (r : Round n K) (i : Fin n) (hi : i ∈ r.keys) : Rename n :=
  ⟨i,r.offset i,fun x => insensitive (r.reads i hi) x i (r.fresh i hi i hi)⟩

theorem insert (r : Round n K) (s : List (Fin n)) (i : Fin n) (hi : i ∈ r.keys)
    (sub : s ⊆ r.keys) (ne : i ∉ s) (x : Vec n) :
    batch r (i::s) x = batch r s (applyName (entry r i hi) x) := by
  funext j
  by_cases e : j = i
  · subst j
    simp only [batch,List.mem_cons,true_or,eq_self,↓reduceIte,ne]
    exact (coordinate (entry r i hi) x).symm
  have same : applyName (entry r i hi) x j = x j := by
    unfold applyName
    split <;> simp [entry,toggle,e]
  by_cases m : j ∈ s
  · have a : r.offset j (applyName (entry r i hi) x) = r.offset j x := by
      unfold applyName
      split
      · exact insensitive (r.reads j (sub m)) x i (r.fresh j (sub m) i hi)
      · rfl
    simp [batch,m,a,same]
  · simp [batch,m,e,same]

theorem simultaneous {p : Law (Vec n)} (hp : Fair p) (r : Round n K)
    (s : List (Fin n)) (nd : s.Nodup) (sub : s ⊆ r.keys) (f : Vec n → Nat) :
    p.M (fun x => f (batch r s x)) = p.M f := by
  induction s with
  | nil =>
    have a : batch r [] = id := by funext x i; simp [batch]
    rw [a]; rfl
  | cons i s ih =>
    obtain ⟨ne,h⟩ := List.nodup_cons.mp nd
    have a : i ∈ r.keys := sub (by simp)
    have b : s ⊆ r.keys := fun _ m => sub (List.mem_cons_of_mem _ m)
    simp only [insert r s i a b ne]
    exact (rotate hp (entry r i a) (fun y => f (batch r s y))).trans (ih h b)

def rounds : List (Round n K) → Vec n → Vec n
  | [], x => x
  | r::rs, x => rounds rs (batch r r.keys x)

theorem independent {p : Law (Vec n)} (hp : Fair p) (rs : List (Round n K)) (f : Vec n → Nat) :
    p.M (fun x => f (rounds rs x)) = p.M f := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact (simultaneous hp r _ r.distinct (fun _ h => h)
      (fun y => f (rounds rs y))).trans ih

def deps (r : Round n K) (i : Fin n) : List (Fin n) :=
  if i ∈ r.keys then i :: r.sites i else [i]

theorem batchLocal (r : Round n K) (i : Fin n) :
    Local (deps r i) (fun x => batch r r.keys x i) := by
  intro x y h
  by_cases e : i ∈ r.keys
  · rw [deps,ite_eq_left e,List.forall_mem_cons] at h
    simp [batch,e,h.1,r.reads i e x y h.2]
  · simp [deps,e] at h
    simp [batch,e,h]

theorem dependency (r : Round n K) (s : List (Fin n)) (f : Vec n → α) (h : Local s f) :
    Local (s.flatMap (deps r)) (fun x => f (batch r r.keys x)) ∧
      (s.flatMap (deps r)).length ≤ s.length * (K+1) := by
  constructor
  · intro x y eq
    apply h
    intro i hi
    exact batchLocal r i _ _ (fun j hj => eq j (List.mem_flatMap.mpr ⟨i,hi,hj⟩))
  · clear h
    induction s with
    | nil => simp
    | cons i s ih =>
      have a : (deps r i).length ≤ K+1 := by
        by_cases e : i ∈ r.keys
        · simpa [deps,e] using r.small i e
        · simp [deps,e]
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      omega

theorem bounded (rs : List (Round n K)) (s : List (Fin n)) (f : Vec n → α) (h : Local s f) :
    ∃ t, Local t (fun x => f (rounds rs x)) ∧ t.length ≤ s.length * (K+1)^rs.length := by
  induction rs with
  | nil => exact ⟨s,h,by simp⟩
  | cons r rs ih =>
    obtain ⟨t,loc,b⟩ := ih
    have u := dependency r t _ loc
    refine ⟨_,u.1,Nat.le_trans u.2 ?_⟩
    rw [List.length_cons,Nat.pow_succ,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ b

/-- Unnormalized measures are placed on a common scale. Tests can
use repeated site labels. The event itself is Boolean. -/
def Close (p : Law (Vec n)) (q : Law α) (raw : α → Vec n) (d e : Nat) :=
  ∀ s : List (Fin n), s.length ≤ d → ∀ f : Vec n → Bool, Local s f →
    (p.M (fun x => bit (f x)) ≤ q.M (fun a => bit (f (raw a))) + e ∧
     q.M (fun a => bit (f (raw a))) ≤ p.M (fun x => bit (f x)) + e)

theorem transfer {p : Law (Vec n)} {q : Law α} {raw : α → Vec n}
    (hp : Fair p) (rs : List (Round n K)) (d e : Nat)
    (law : Close p q raw (d*(K+1)^rs.length) e) :
    Close p q (fun a => rounds rs (raw a)) d e := by
  intro s hs f h
  obtain ⟨t,loc,b⟩ := bounded rs s f h
  have z := law t (Nat.le_trans b (Nat.mul_le_mul_right _ hs)) _ loc
  rw [independent hp rs (fun x => bit (f x))] at z
  exact z

theorem promote {p : Law (Vec n)} {q : Law α} {raw : α → Vec n}
    (hp : Fair p) (i : Fin n) (g : Vec n → Mask) (s : List (Fin n))
    (h : Local s g) (fresh : i ∉ s) (z : α → Bool) (e : Nat)
    (law : Close p q raw (s.length+1) e) :
    q.M (fun b => bit (proxy (g (raw b)) (raw b i) ^^ z b)) ≤
      3 * q.M (fun b => bit (raw b i ^^ g (raw b) (z b))) + 3 * e := by
  apply error p hp q raw i g (fun x => insensitive h x i fresh) z e
  · exact (law s (by omega) (fun x => flat (g x))
      (fun x y k => congrArg flat (h x y k))).2
  · refine (law (i::s) (by simp) (fun x => miss (g x) (x i)) ?_).1
    intro x y k
    rw [List.forall_mem_cons] at k
    simp only [h x y k.2,k.1]

end Sparse.Name
#print axioms Sparse.Name.insert
#print axioms Sparse.Name.simultaneous
#print axioms Sparse.Name.independent
#print axioms Sparse.Name.batchLocal
#print axioms Sparse.Name.dependency
#print axioms Sparse.Name.bounded
#print axioms Sparse.Name.transfer
#print axioms Sparse.Name.promote
