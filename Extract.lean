import Packing
import Prune
import Substitute

namespace Sparse.Extract
open Sparse.Cut Sparse.Pack Sparse.Elim Sparse.Groups
open scoped Classical
variable {m w : Nat} {ι : Type}

abbrev Tree (m w : Nat) := Chain (Source m w)
abbrev Param (t : Tree m w) := Sum (Fin w) (Wire t)
abbrev Entry (t : Tree m w) := Label t × Expr (Label t)

def raw (t : Tree m w) (i : Fin m) : Label t := .inl (.inl i)
def par (t : Tree m w) : Param t → Label t
  | .inl j => .inl (.inr (.inl j))
  | .inr j => .inr j

def input (t : Tree m w) : Label t → Option (Fin m)
  | .inl (.inl j) => some j
  | _ => none

def state (t : Tree m w) (x : Fin m → Bool) (z : Param t → Bool) :=
  env t x (fun i => z (.inl i)) (fun i => z (.inr i))

theorem leafWeight (e : Expr ι) (f : ι → Nat) :
    ((leaves e).map f).sum = weight f e := by
  induction e <;> simp_all [leaves,weight,List.sum_append]

noncomputable def dot (i j : ι) := if j = i then 1 else 0

theorem used (e : Expr ι) (i : ι) (h : i ∈ leaves e) :
    0 < weight (dot i) e := by
  rw [← leafWeight]
  have a := part _ i (dot i) h
  simp [dot] at a; exact a

noncomputable def rule (t : Tree m w) (default : Fin m) (r : Entry t) : Rule m (Param t) where
  dst := (input t r.1).getD default
  src := (leaves r.2).filterMap (input t)
  uses := fun j => weight (dot (par t j)) r.2
  out := fun x z => ev (state t x z) r.2
  loc := by
    intro z x y h
    apply frozen
    intro i hi
    match i with
    | .inl (.inl j) => exact h j (List.mem_filterMap.mpr ⟨_,hi,rfl⟩)
    | .inl (.inr (.inl _)) | .inl (.inr (.inr _)) | .inr _ => rfl
  agree := by
    intro x z u h
    apply frozen
    intro i hi
    match i with
    | .inl (.inl _) | .inl (.inr (.inr _)) => rfl
    | .inl (.inr (.inl j)) => exact h (.inl j) (used _ _ hi)
    | .inr j => exact h (.inr j) (used _ _ hi)

noncomputable def rules (t : Tree m w) (d : Fin m) := (guess t).map (rule t d)

theorem belongs (t : Tree m w) (d : Fin m) (r : Entry t) (hr : r ∈ guess t) :
    raw t (rule t d r).dst = r.1 ∧ reads t (rule t d r).dst = 1 := by
  have h := privateKey (first t) (forest t) r.1 (List.mem_map_of_mem hr)
  match k : r.1 with
  | .inl (.inl i) =>
    rw [k] at h
    simp [first] at h
    simp [raw,rule,k,input,h]
  | .inl (.inr _) | .inr _ => rw [k] at h; contradiction

theorem dstOrder (t : Tree m w) (d : Fin m) :
    ((rules t d).map Rule.dst).map (raw t) = (guess t).map Prod.fst := by
  rw [rules,List.map_map,List.map_map]
  exact List.map_congr_left (fun r hr => (belongs t d r hr).1)

theorem firstAvoid (t : Tree m w) (r : Entry t) (hr : r ∈ guess t) :
    ∀ i ∈ leaves r.2, first t i = false := by
  let f : Label t → Nat := fun i => if first t i then 1 else 0
  have b := (accounting (first t) (forest t) f).2
  have e : (fun i => if first t i then 0 else f i) = fun _ => 0 := by
    funext i; simp [f]
  rw [e] at b
  have z : bill (fun _ => 0) (forest t) = 0 := by
    simp [bill,show weight (fun _ : Label t => 0) = fun _ => 0 from funext zeroWeight,nilCost]
  rw [z] at b
  have a := part (guess t) r (fun v => weight f v.2) hr
  unfold guess at a
  intro i hi
  have u := part _ i f hi
  rw [leafWeight] at u
  cases k : first t i with
  | false => rfl
  | true =>
    have g : f i = 1 := by simp [f,k]
    omega

theorem cleanRules (t : Tree m w) (d : Fin m) : fresh (rules t d) := by
  constructor
  · have h := distinct t
    rw [← dstOrder t d,List.Nodup,List.pairwise_map] at h
    apply List.Pairwise.imp _ h
    intro i j a e
    exact a (congrArg _ e)
  · intro i hi j hj h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hj
    obtain ⟨k,hk,e⟩ := List.mem_filterMap.mp h
    have a := firstAvoid t s hs k hk
    match k with
    | .inl (.inl u) =>
      have eq : u = (rule t d r).dst := Option.some.inj e
      simp [first,eq,(belongs t d r hr).2] at a
    | .inl (.inr _) | .inr _ => contradiction

theorem ones (l : List ι) : (l.map fun _ => 1).sum = l.length := by
  induction l <;> simp_all [Nat.add_comm]

theorem sizeGuess (t : Tree m w) : (guess t).length = (once t).length := by
  let u : Label t → Nat := fun i => if first t i then 1 else 0
  have h := (accounting (first t) (forest t) (fun _ => 1)).1
  rw [ones,List.length_map] at h
  change (guess t).length = bill u (forest t) at h
  rw [h,Cut.total]
  have z (j : Wire t) : u (.inr j) = 0 := rfl
  simp only [z,Nat.mul_zero,nilCost,Nat.add_zero]
  have e : (fun j => u (.inl j)) = fun j =>
      ((once t).map fun i => spike (w:=w) i j).sum := by
    funext j
    cases j with
    | inl j =>
      rw [spikeSum (once t) ((List.nodup_finRange m).filter _) j]
      simp [once,u,first]
    | inr j =>
      suffices ∀ l : List (Fin m), (l.map (fun i => spike (w:=w) i (.inr j))).sum = 0 from
        (this _).symm
      intro l; induction l <;> simp_all [spike]
  rw [e,bySource]
  have a : (once t).map (reads t) = (once t).map (fun _ => 1) :=
    List.map_congr_left (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
  rw [a,ones]

theorem boundSingle (p : ι → Bool) (e : Expr ι) :
    (predictions p [e]).length +
      ((predictions p [e]).map fun z => (leaves z.2).length).sum ≤ (leaves e).length := by
  obtain ⟨a,b⟩ := accounting p [e] (fun _ => 1)
  rw [ones,List.length_map] at a
  simp only [bill,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at a b
  have h : (fun i => (if p i then 1 else 0) + (if p i then 0 else 1)) =
      (fun _ => 1 : ι → Nat) := by
    funext i; cases p i <;> rfl
  have k := weightAdd (fun i => if p i then 1 else 0) (fun i => if p i then 0 else 1) e
  rw [h] at k
  simp only [countLeaves]
  omega

theorem ruleSize (t : Tree m w) (K : Nat) (pack : Packed K t) (d : Fin m) :
    ∀ r ∈ rules t d, r.src.length + 1 ≤ 2*K+1 := by
  intro a ha
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  obtain ⟨e,he,h⟩ := List.mem_flatMap.mp hr
  have m : r ∈ predictions (first t) [e] := by simpa [predictions] using h
  have l := part (predictions (first t) [e]) r (fun z => (leaves z.2).length) m
  have z := List.length_pos_of_mem m
  have k := boundSingle (first t) e
  have b := width t K pack _ he
  have y : (rule t d r).src.length ≤ (leaves r.2).length := List.length_filterMap_le _ _
  omega

end Sparse.Extract
#print axioms Sparse.Extract.leafWeight
#print axioms Sparse.Extract.used
#print axioms Sparse.Extract.belongs
#print axioms Sparse.Extract.dstOrder
#print axioms Sparse.Extract.firstAvoid
#print axioms Sparse.Extract.cleanRules
#print axioms Sparse.Extract.ones
#print axioms Sparse.Extract.sizeGuess
#print axioms Sparse.Extract.boundSingle
#print axioms Sparse.Extract.ruleSize
