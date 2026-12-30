import Rules

namespace Sparse.Groups
open Sparse.Affine
open scoped Classical
variable {n : Nat} {α β : Type}

def support (xs : List (Rule n β)) := xs.flatMap fun r => r.dst :: r.src

theorem near (xs : List (Rule n β)) (d : Nat)
    (bound : ∀ r ∈ xs, r.src.length + 1 ≤ d) :
    (support xs).length ≤ xs.length*d := by
  unfold support
  induction xs with
  | nil => simp
  | cons r xs ih =>
    rw [List.forall_mem_cons] at bound
    have := ih bound.2
    rw [List.flatMap_cons,List.length_append,List.length_cons,List.length_cons,Nat.succ_mul]
    omega

theorem possibleLocal (xs : List (Rule n β)) :
    Local (support xs) (fun x => decide (Possible xs x)) := by
  intro x y h
  have eq : Possible xs x ↔ Possible xs y := by
    apply exists_congr
    intro z
    unfold fits
    apply forall_congr'
    intro r
    apply forall_congr'
    intro hr
    have a : ∀ i ∈ r.dst::r.src, x i = y i :=
      fun i hi => h i (List.mem_flatMap.mpr ⟨r,hr,hi⟩)
    rw [List.forall_mem_cons] at a
    rw [a.1,show r.out x z = r.out y z from r.loc z x y a.2]
  simp [eq]

noncomputable def miss (r : Rule n β) (x : Vec n) (z : β → Bool) :=
  flag (x r.dst ≠ r.out x z)

theorem point (xs : List (Rule n β)) (x : Vec n) (z : β → Bool) :
    1 ≤ flag (Possible xs x) + (xs.map (fun r => miss r x z)).sum := by
  by_cases h : Possible xs x
  · simp [flag,h]
  have k : ¬fits xs x z := fun e => h ⟨_,e⟩
  obtain ⟨r,f⟩ := Classical.not_forall.mp k
  have hr : r ∈ xs := Classical.byContradiction (fun e => f (fun t => False.elim (e t)))
  have d : x r.dst ≠ r.out x z := fun e => f (fun _ => e)
  have u := memberBound xs (fun i => miss i x z) r hr
  rw [show miss r x z = 1 by simp [miss,flag,d]] at u
  omega

noncomputable def loss (q : Law α) (raw : α → Vec n) (actual : α → β → Bool)
    (r : Rule n β) := q.M (fun a => miss r (raw a) (actual a))

theorem gap {p : Law (Vec n)} {q : Law α} {raw : α → Vec n} {k e : Nat}
    (hp : Name.Fair p) (same : mass p = mass q) (law : Name.Close p q raw k e)
    (err : 4*e ≤ mass q) (actual : α → β → Bool)
    (bs : List β) (all : ∀ i, i ∈ bs) (xs : List (Rule n β)) (h : fresh xs)
    (small : (support xs).length ≤ k) (low : charge use active bs xs < xs.length) :
    mass q ≤ 4 * (xs.map (loss q raw actual)).sum := by
  have a := half p hp bs all xs h low
  have b := (law _ small _ (possibleLocal xs)).2
  have eq (x : Vec n) : bit (decide (Possible xs x)) = flag (Possible xs x) := by
    simp [bit,flag]
  simp only [eq] at b
  have t := q.mono (fun _ => 1) (fun a => flag (Possible xs (raw a)) +
    (xs.map (fun r => miss r (raw a) (actual a))).sum)
    (fun a => point xs (raw a) (actual a))
  rw [q.add,sumLaw q xs (fun r a => miss r (raw a) (actual a)),constM] at t
  unfold loss
  omega

theorem packing {p : Law (Vec n)} {q : Law α} {raw : α → Vec n} {K d e : Nat}
    (hp : Name.Fair p) (same : mass p = mass q) (law : Name.Close p q raw (K*d) e)
    (err : 4*e ≤ mass q) (actual : α → β → Bool)
    (bs : List β) (all : ∀ i, i ∈ bs) (xs : List (Rule n β)) (h : fresh xs)
    (bound : ∀ r ∈ xs, r.src.length+1 ≤ d) :
    xs.length * ((K+1)*mass q) ≤ charge use fee bs xs * ((K+1)*mass q) +
      xs.length * mass q + (K+1)*(4*(xs.map (loss q raw actual)).sum) := by
  apply account
  intro a b perm small low
  have sub : a ⊆ xs := fun _ ha => perm.mem_iff.mpr (List.mem_append.mpr (.inl ha))
  have nd := (perm.map Rule.dst).nodup_iff.mp h.1
  rw [List.map_append] at nd
  have f : fresh a := ⟨(List.nodup_append.mp nd).1,
    fun i hi j hj => h.2 _ (sub hi) _ (sub hj)⟩
  exact gap hp same law err actual bs all a f
    (Nat.le_trans (near a d (fun _ hr => bound _ (sub hr))) (Nat.mul_le_mul_right _ small)) low

end Sparse.Groups
#print axioms Sparse.Groups.near
#print axioms Sparse.Groups.possibleLocal
#print axioms Sparse.Groups.point
#print axioms Sparse.Groups.gap
#print axioms Sparse.Groups.packing
