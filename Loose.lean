import Errors

namespace Sparse.Extract
open Sparse.Cut Sparse.Pack Sparse.Elim
open scoped Classical
variable {ι α : Type} {m w M : Nat}

theorem projection (xs : List ι) (nd : xs.Nodup) (l : List (ι → Bool))
    (cover : ∀ x : ι → Bool, ∃ z ∈ l, ∀ i ∈ xs, z i = x i) :
    2^xs.length ≤ l.length := by
  induction xs generalizing l with
  | nil =>
    obtain ⟨z,hz,_⟩ := cover (fun _ => false)
    exact List.length_pos_of_mem hz
  | cons i xs ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    have half (b : Bool) (p : (ι → Bool) → Bool) (h : ∀ z, z i = b → p z = true) :
        2^xs.length ≤ (l.filter p).length := by
      apply ih nd
      intro x
      obtain ⟨z,hz,a⟩ := cover (fun j => if j = i then b else x j)
      rw [List.forall_mem_cons] at a
      refine ⟨z,List.mem_filter.mpr ⟨hz,h z (by simpa using a.1)⟩,?_⟩
      intro j hj
      have ne : j ≠ i := by intro e;subst j;contradiction
      simpa [ne] using a.2 j hj
    have q := half true (fun v => v i) (by simp)
    have u := half false (fun v => !(v i)) (by simp)
    have := Sparse.partition l (fun v => v i)
    rw [List.length_cons,Nat.pow_succ]; omega

theorem unused {x : ι → Bool} {free : ι → Prop} {es : List (Expr ι)}
    {l : List (ι → Bool)} (f : Fiber x free es l) (small : l.length ≤ 2^M)
    (xs : List ι) (nd : xs.Nodup) (live : ∀ i ∈ xs, free i)
    (absent : ∀ i ∈ xs, bill (dot i) es = 0) : xs.length ≤ M := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply Nat.le_trans _ small
  apply projection xs nd
  intro y
  let v := fun i => if i ∈ xs then y i else x i
  have sat : ok v es := by
    intro e he
    refine (frozen _ _ _ ?_).trans (f.sat e he)
    intro i hi
    have k : i ∉ xs := by
      intro h
      have a := part es e (weight (dot i)) he
      have b := used e i hi
      have c := absent i h
      unfold bill at c
      omega
    simp [v,k]
  obtain ⟨z,hz,e⟩ := f.cover v sat (fun i hi => by
    have k : i ∉ xs := fun h => hi (live i h)
    simp [v,k])
  exact ⟨z,hz,fun i h => by simpa [v,h] using (e i (live i h)).symm⟩

theorem rootsND (t : Chain α) : (roots t).Nodup := by
  induction t with
  | out => exact List.nodup_nil
  | letE a t ih =>
    rw [roots,List.nodup_cons]
    refine ⟨by simp,?_⟩
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp _ ih
    intro i j h e; exact h (Option.some.inj e)

noncomputable def loose (t : Tree m w) (i : Wire t) :=
  decide (bill (dot (.inr i)) (reduced (first t) (forest t)) = 0)

theorem looseBound (t : Tree m w) (x : Fin m → Bool) (z : Fin w → Bool)
    (a : Wire t → Bool) (h : Solves t (feed x z) a)
    (l : List (Fin m → Bool)) (catalog : ∀ y, Accept (eval t) y → y ∈ l)
    (small : l.length ≤ 2^M) :
    ((roots t).filter (loose t)).length ≤ M +
      (pins (first t) (env t x z a) (forest t)).length := by
  let s := ((roots t).filter (loose t)).map (Sum.inr : Wire t → Label t)
  have nd : s.Nodup := by
    unfold s
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp _ ((rootsND t).filter (loose t))
    intro i j hi e; exact hi (Sum.inr.inj e)
  let v := env t x z a
  let p := fun i => decide (i ∈ pins (first t) v (forest t))
  have prior : (s.filter p).length ≤ (pins (first t) v (forest t)).length := by
    apply List.Nodup.length_le_of_subset (nd.filter p)
    exact fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2
  have g := step (start t x z a h l catalog) (first t) (by
    rintro ((i|j)|k) hi
    · trivial
    · contradiction
    · contradiction) (distinct t)
  have left : (s.filter fun i => !(p i)).length ≤ M := by
    apply unused g (by simpa [catalogFor] using small) _ (nd.filter _)
    · intro i hi
      obtain ⟨mem,k⟩ := List.mem_filter.mp hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
      exact ⟨trivial,rfl,by simpa [p,v] using k⟩
    · intro i hi
      obtain ⟨j,mem,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hi).1
      have e := of_decide_eq_true (List.mem_filter.mp mem).2
      have z : ∀ es : List (Expr (Label t)),
          bill (dot (.inr j)) (reduced (first t) (retain (first t) v es)) ≤
          bill (dot (.inr j)) (reduced (first t) es) := by
        intro es
        unfold bill reduced retain
        induction es with
        | nil => exact Nat.le_refl _
        | cons b es ih =>
          cases k : bad v (separate (first t) b) <;>
            simp only [List.filter_cons,k,Bool.not_true,Bool.not_false,Bool.false_eq_true,
              ↓reduceIte,List.flatMap_cons,List.map_append,List.sum_append] <;> omega
      exact Nat.eq_zero_of_le_zero (Nat.le_trans (z _) (Nat.le_of_eq e))
  have q := Sparse.partition s p
  have eq : s.length = ((roots t).filter (loose t)).length := List.length_map _
  change _ ≤ M + (pins (first t) v (forest t)).length
  rw [← eq,← q,Nat.add_comm M]
  exact Nat.add_le_add prior left

end Sparse.Extract
#print axioms Sparse.Extract.projection
#print axioms Sparse.Extract.unused
#print axioms Sparse.Extract.rootsND
#print axioms Sparse.Extract.looseBound
