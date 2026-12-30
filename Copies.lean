import Witness

namespace Sparse.Copies
open Sparse.Groups Sparse.Affine
variable {m : Nat} {β α : Type}

def hits (i : β) (rs : List (Rule m β)) := (rs.filter fun r => 0 < r.uses i).length

theorem hitsBound (i : β) (rs : List (Rule m β)) :
    hits i rs ≤ Groups.count use i rs ∧ hits i rs ≤ rs.length := by
  refine ⟨?_,List.length_filter_le _ _⟩
  unfold hits Groups.count
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    change _ ≤ r.uses i + _
    simp only [decide_eq_true_eq]
    split
    · rw [List.length_cons];omega
    · omega

def idx (L : Nat) (rs : List (Rule m β)) (i : β) : Fin (L+1) :=
  ⟨min L (hits i rs / 2),by omega⟩

def copy (L : Nat) (rs : List (Rule m β)) (r : Rule m β) : Rule m (β × Fin (L+1)) where
  dst := r.dst
  src := r.src
  uses := fun j => if 0 < r.uses j.1 ∧ j.2 = idx L rs j.1 then 1 else 0
  out := fun x z => r.out x (fun i => z (i,idx L rs i))
  loc := fun _ => r.loc _
  agree := by
    intro x z w h
    apply r.agree
    intro i hi
    exact h (i,idx L rs i) (by simp [hi])

def expand (L : Nat) : List (Rule m β) → List (Rule m (β × Fin (L+1)))
  | [] => []
  | r::rs => copy L rs r :: expand L rs

theorem preserve (L : Nat) (rs : List (Rule m β)) (p : Rule m β → α)
    (q : Rule m (β × Fin (L+1)) → α)
    (h : ∀ r t, q (copy L t r) = p r) : (expand L rs).map q = rs.map p := by
  induction rs <;> simp_all [expand]

theorem size (L : Nat) (rs : List (Rule m β)) : (expand L rs).length = rs.length := by
  induction rs <;> simp_all [expand]

theorem orig (L : Nat) (rs : List (Rule m β)) (u : Rule m (β × Fin (L+1)))
    (h : u ∈ expand L rs) : ∃ r ∈ rs, u.dst = r.dst ∧ u.src = r.src := by
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    rw [expand] at h
    rcases List.mem_cons.mp h with rfl|e
    · exact ⟨r,by simp,rfl,rfl⟩
    obtain ⟨a,b,c⟩ := ih e
    exact ⟨a,List.mem_cons_of_mem _ b,c⟩

theorem privateTargets (L : Nat) (rs : List (Rule m β)) (h : fresh rs) :
    fresh (expand L rs) := by
  refine ⟨by rw [preserve L rs Rule.dst _ (fun _ _ => rfl)]; exact h.1,?_⟩
  intro u hu v hv
  obtain ⟨a,ha,e,_⟩ := orig _ _ _ hu
  obtain ⟨b,hb,_,f⟩ := orig _ _ _ hv
  rw [e,f]; exact h.2 _ ha _ hb

theorem two (L : Nat) (rs : List (Rule m β)) (len : rs.length ≤ L)
    (i : β) (j : Fin (L+1)) :
    Groups.count use (i,j) (expand L rs) ≤ min 2 (hits i rs - 2*j.val) := by
  induction rs with
  | nil => simp [Groups.count,expand,hits]
  | cons r rs ih =>
    rw [List.length_cons] at len
    have b := ih (by omega)
    have z := (hitsBound i rs).2
    have k : (idx L rs i).val = hits i rs / 2 := Nat.min_eq_right (by omega)
    have eq : hits i (r::rs) = if 0 < r.uses i then hits i rs + 1 else hits i rs := by
      unfold hits; by_cases e : 0 < r.uses i <;> simp [e]
    rw [eq,expand]
    change (if 0 < r.uses i ∧ j = idx L rs i then 1 else 0) +
      Groups.count use (i,j) (expand L rs) ≤ _
    split
    · next a =>
        rw [ite_eq_left a.1]
        have e := (congrArg Fin.val a.2).trans k
        omega
    · split <;> omega

def copies (L : Nat) (bs : List β) : List (β × Fin (L+1)) :=
  bs.flatMap (fun i => (List.finRange (L+1)).map (Prod.mk i))

theorem present (L : Nat) (bs : List β) (h : ∀ i, i ∈ bs) :
    ∀ k, k ∈ copies L bs := by
  rintro ⟨i,j⟩
  exact List.mem_flatMap.mpr ⟨i,h i,List.mem_map_of_mem (List.mem_finRange j)⟩

theorem prices (L : Nat) (rs : List (Rule m β)) (len : rs.length ≤ L)
    (i : β) :
    charge use fee ((List.finRange (L+1)).map (Prod.mk i)) (expand L rs) ≤
      (Groups.count use i rs + 1)/2 := by
  let k := (Groups.count use i rs + 1)/2
  let p := fun j : Fin (L+1) => decide (j.val < k)
  let s := (List.finRange (L+1)).filter p
  have nd : (s.map Fin.val).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp _ ((List.nodup_finRange _).filter p)
    intro a b ne e; exact ne (Fin.ext e)
  have size : s.length ≤ k := by
    have sub : s.map Fin.val ⊆ List.range k := by
      intro a ha
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      exact List.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp hj).2)
    simpa using nd.length_le_of_subset sub
  suffices ∀ l : List (Fin (L+1)),
      charge use fee (l.map (Prod.mk i)) (expand L rs) ≤ (l.filter p).length from
    Nat.le_trans (this _) size
  intro l
  induction l with
  | nil => exact Nat.le_refl _
  | cons j l ih =>
    have a := two L rs len i j
    have b := (hitsBound i rs).1
    have c : fee (Groups.count use (i,j) (expand L rs)) ≤ if p j then 1 else 0 := by
      unfold fee p k
      simp only [decide_eq_true_eq]
      split <;> split <;> omega
    unfold Groups.charge at ih ⊢
    rw [List.map_cons,List.map_cons,List.sum_cons,List.filter_cons]
    cases e : p j <;> simp only [e,Bool.false_eq_true,↓reduceIte,List.length_cons] at c ⊢ <;> omega

def halfPrice (k : Nat) := (k+1)/2

theorem cost (L : Nat) (rs : List (Rule m β)) (len : rs.length ≤ L) (bs : List β) :
    charge use fee (copies L bs) (expand L rs) ≤ charge use halfPrice bs rs := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons i bs ih =>
    unfold Groups.charge copies at ih ⊢
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (prices L rs len i) ih

theorem pairing {p : Law (Vec m)} {q : Law α} {raw : α → Vec m} {K d e : Nat}
    (hp : Name.Fair p) (same : mass p = mass q) (law : Name.Close p q raw (K*d) e)
    (err : 4*e ≤ mass q) (actual : α → β → Bool)
    (bs : List β) (all : ∀ i, i ∈ bs) (xs : List (Rule m β)) (h : fresh xs)
    (bound : ∀ r ∈ xs, r.src.length+1 ≤ d) :
    xs.length * ((K+1)*mass q) ≤ charge use halfPrice bs xs * ((K+1)*mass q) +
      xs.length * mass q + (K+1)*(4*(xs.map (loss q raw actual)).sum) := by
  let L := xs.length
  let z := fun a (i : β × Fin (L+1)) => actual a i.1
  have b : ∀ r ∈ expand L xs, r.src.length+1 ≤ d := by
    intro r hr
    obtain ⟨u,hu,_,e⟩ := orig _ _ _ hr
    rw [e];exact bound u hu
  have a := packing hp same law err z _ (present L bs all) _ (privateTargets L xs h) b
  rw [size,preserve L xs (loss q raw actual) _ (fun _ _ => rfl)] at a
  exact Nat.le_trans a (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (cost L xs (Nat.le_refl _) bs)) (Nat.le_refl _)) (Nat.le_refl _))

end Sparse.Copies
#print axioms Sparse.Copies.hitsBound
#print axioms Sparse.Copies.preserve
#print axioms Sparse.Copies.size
#print axioms Sparse.Copies.orig
#print axioms Sparse.Copies.privateTargets
#print axioms Sparse.Copies.two
#print axioms Sparse.Copies.present
#print axioms Sparse.Copies.prices
#print axioms Sparse.Copies.cost
#print axioms Sparse.Copies.pairing
