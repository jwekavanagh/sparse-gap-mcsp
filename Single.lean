import Fees

namespace Sparse.Single
open Sparse.Extract Sparse.Cut Sparse.Elim
open scoped Classical
variable {ι α : Type}

abbrev Pair (ι : Type) := ι × Expr ι
noncomputable def planned (p x : ι → Bool) (es : List (Expr ι)) :=
  predictions p (retain p x es)

def charge (f : ι → Nat) (rs : List (Pair ι)) :=
  (rs.map fun r => weight f r.2).sum

theorem splitBill (p x : ι → Bool) (es : List (Expr ι)) (f : ι → Nat) :
    bill f (protect p x es) + bill f (retain p x es) = bill f es := by
  unfold bill protect retain
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases k : bad x (separate p e) <;>
      simp only [List.filter_cons,k,Bool.not_true,Bool.not_false,Bool.false_eq_true,
        ↓reduceIte,List.map_cons,List.sum_cons] <;> omega

theorem outsideBill (p x : ι → Bool) (es : List (Expr ι)) (i : ι) (hi : p i = false) :
    bill (dot i) (protect p x es) + bill (dot i) (reduced p (retain p x es)) +
      charge (dot i) (planned p x es) = bill (dot i) es := by
  have a := (accounting p (retain p x es) (dot i)).2
  have b : (fun j => if p j then 0 else dot i j) = dot i := by
    funext j; by_cases e : j = i <;> simp [e,dot,hi]
  rw [b] at a
  rw [Nat.add_assoc,charge,planned,a,splitBill]

theorem different (f : α → Nat) (xs : List α) (k : (xs.map f).sum ≤ 1)
    (r s : α) (hr : r ∈ xs) (hs : s ∈ xs) (u : 0 < f r) (v : 0 < f s) : r = s := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons] at k
    rcases List.mem_cons.mp hr with e|m <;> rcases List.mem_cons.mp hs with d|n
    · exact e.trans d.symm
    · have := part _ _ f n; rw [e] at u; omega
    · have := part _ _ f m; rw [d] at v; omega
    · exact ih (by omega) m n

noncomputable def patched (x y single : ι → Bool) (rs : List (Pair ι)) (i : ι) :=
  if single i ∧ ∃ r ∈ rs, i ∈ leaves r.2 ∧ y r.1 ≠ x r.1 then false else x i

def clearOnce (x single : ι → Bool) (i : ι) := if single i then false else x i

def SingleUse (p single : ι → Bool) (es : List (Expr ι)) :=
  ∀ i, single i = true → p i = false ∧ bill (dot i) es ≤ 1

theorem safe {p single : ι → Bool} {es : List (Expr ι)} (h : SingleUse p single es)
    (x y : ι → Bool) (i : ι) (a : single i = true)
    (r : Pair ι) (hr : r ∈ planned p x es) (use : i ∈ leaves r.2) :
    bill (dot i) (protect p x es) = 0 ∧
    bill (dot i) (reduced p (retain p x es)) = 0 ∧
    patched x y single (planned p x es) i =
      if y r.1 ≠ x r.1 then false else x i := by
  obtain ⟨b,c⟩ := h i a
  rw [← outsideBill p x es i b] at c
  unfold charge at c
  have l := part (planned p x es) r (fun t : Pair ι => weight (dot i) t.2) hr
  have m := used _ _ use
  refine ⟨by omega,by omega,?_⟩
  unfold patched
  by_cases eq : y r.1 = x r.1
  · have no : ¬∃ t ∈ planned p x es, i ∈ leaves t.2 ∧ y t.1 ≠ x t.1 := by
      rintro ⟨t,ht,u,n⟩
      have z := different (fun t : Pair ι => weight (dot i) t.2) (planned p x es)
        (by omega) r t hr ht m (used _ _ u)
      subst t; contradiction
    simp [no,eq]
  · have yes : ∃ t ∈ planned p x es, i ∈ leaves t.2 ∧ y t.1 ≠ x t.1 := ⟨r,hr,use,eq⟩
    simp [a,yes,eq]

theorem noReads (i : ι) (es : List (Expr ι)) (h : bill (dot i) es = 0)
    (e : Expr ι) (he : e ∈ es) (hi : i ∈ leaves e) : False := by
  have := part es e (weight (dot i)) he
  have := used _ _ hi
  unfold bill at h; omega

theorem changeOne {p single : ι → Bool} {es : List (Expr ι)} (h : SingleUse p single es)
    (x y : ι → Bool) (r : Pair ι) (hr : r ∈ planned p x es) :
    ev (patched x y single (planned p x es)) r.2 =
      ev (if y r.1 ≠ x r.1 then clearOnce x single else x) r.2 := by
  apply frozen
  intro i hi
  cases k : single i with
  | false => split <;> simp [patched,clearOnce,k]
  | true => rw [(safe h x y i k r hr hi).2.2]; split <;> simp [clearOnce,k]

noncomputable def differs (x single : ι → Bool) (r : Pair ι) :=
  decide (x r.1 ≠ ev (clearOnce x single) r.2)

theorem chooseChanges {p single : ι → Bool} {es : List (Expr ι)}
    (h : SingleUse p single es) (x y : ι → Bool) (sat : ok x es)
    (nd : ((predictions p es).map Prod.fst).Nodup) :
    ∃ v, ok v es ∧ (∀ i, p i = false → single i = false → v i = x i) ∧
      ∀ r ∈ planned p x es, differs x single r = true → v r.1 = y r.1 := by
  let w := patched x y single (planned p x es)
  have fix : ∀ i, w i ≠ x i → bill (dot i) (protect p x es) = 0 ∧
      bill (dot i) (reduced p (retain p x es)) = 0 := by
    intro i ne
    unfold w patched at ne
    split at ne
    · next k =>
        obtain ⟨a,r,hr,u,_⟩ := k
        have t := safe h x y i a r hr u
        exact ⟨t.1,t.2.1⟩
    · contradiction
  have pin (i) (hi : i ∈ pins p x es) : w i = x i := by
    obtain ⟨e,he,k⟩ := List.mem_flatMap.mp hi
    exact Classical.byContradiction fun ne => noReads i _ (fix i ne).1 e he k
  have keep : ok w (reduced p (retain p x es)) := by
    intro e he
    refine (frozen _ _ _ ?_).trans ((sample p x es sat).1 e he)
    exact fun i hi => Classical.byContradiction fun ne => noReads i _ (fix i ne).2 e he hi
  obtain ⟨a,ha,e⟩ := replay p x w es sat nd pin keep
  refine ⟨_,ha,fun i u t => by simp [mix,w,patched,u,t],?_⟩
  intro r hr d
  have k := privateKey p (retain p x es) r.1 (List.mem_map_of_mem hr)
  have b : a r.1 = ev w r.2 := e _ hr
  rw [mix,k,ite_eq_left rfl,b,changeOne h x y r hr]
  by_cases eq : y r.1 = x r.1
  · have ex := (sample p x es sat).2 r hr
    simp [eq,ex]
  · have ne := of_decide_eq_true d
    rw [ite_eq_left eq]
    exact (by decide : ∀ x y z : Bool, x ≠ z → y ≠ x → z = y) _ _ _ ne eq

theorem keptND (p x : ι → Bool) (es : List (Expr ι))
    (nd : ((predictions p es).map Prod.fst).Nodup) :
    ((planned p x es).map Prod.fst).Nodup := by
  unfold planned retain predictions at *
  induction es with
  | nil => exact List.nodup_nil
  | cons e es ih =>
    rw [List.flatMap_cons,List.map_append] at nd
    cases k : bad x (separate p e) with
    | true =>
      simp only [List.filter_cons,k,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      exact ih (List.nodup_append.mp nd).2.1
    | false =>
      simp only [List.filter_cons,k,Bool.not_false,↓reduceIte,List.flatMap_cons,List.map_append]
      obtain ⟨u,v,g⟩ := List.nodup_append.mp nd
      refine List.nodup_append.mpr ⟨u,ih v,?_⟩
      intro i hi j hj
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hj
      obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp hr
      exact g i hi _ (List.mem_map_of_mem (List.mem_flatMap.mpr
        ⟨t,(List.mem_filter.mp ht).1,h⟩))

theorem changedBound {p single : ι → Bool} {es : List (Expr ι)}
    (h : SingleUse p single es) (x : ι → Bool) (sat : ok x es)
    (nd : ((predictions p es).map Prod.fst).Nodup) (l : List (ι → Bool)) (M : Nat)
    (small : l.length ≤ 2^M)
    (cover : ∀ v, ok v es → (∀ i, p i = false → single i = false → v i = x i) →
      ∃ z ∈ l, ∀ i, p i = true → z i = v i) :
    ((planned p x es).filter (differs x single)).length ≤ M := by
  let rs := (planned p x es).filter (differs x single)
  have d : (rs.map Prod.fst).Nodup := by
    have u := keptND p x es nd
    rw [List.Nodup,List.pairwise_map] at u ⊢
    exact u.filter _
  suffices (rs.map Prod.fst).length ≤ M by simpa [rs] using this
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  refine Nat.le_trans (projection _ d l ?_) small
  intro y
  obtain ⟨v,hv,f,g⟩ := chooseChanges h x y sat nd
  obtain ⟨z,hz,k⟩ := cover v hv f
  refine ⟨z,hz,?_⟩
  intro i hi
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
  obtain ⟨u,t⟩ := List.mem_filter.mp hr
  exact (k r.1 (privateKey p (retain p x es) _ (List.mem_map_of_mem u))).trans (g _ u t)

theorem changesAll (p x single : ι → Bool) (es : List (Expr ι)) :
    ((predictions p es).filter (differs x single)).length ≤
      ((planned p x es).filter (differs x single)).length + (pins p x es).length := by
  induction es with
  | nil => simp [planned,pins,predictions,protect,retain]
  | cons e es ih =>
    have a (ts) : predictions p (e::ts) = predictions p [e] ++ predictions p ts := by
      simp [predictions]
    rw [a,List.filter_append,List.length_append]
    unfold planned pins protect retain at *
    have k := List.length_filter_le (differs x single) (predictions p [e])
    have b := boundSingle p e
    cases h : bad x (separate p e) <;>
      simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,
        List.flatMap_cons,List.length_append]
    · rw [a (es.filter fun t => !(bad x (separate p t))),List.filter_append,List.length_append]; omega
    · omega

end Sparse.Single
#print axioms Sparse.Single.splitBill
#print axioms Sparse.Single.outsideBill
#print axioms Sparse.Single.different
#print axioms Sparse.Single.safe
#print axioms Sparse.Single.noReads
#print axioms Sparse.Single.changeOne
#print axioms Sparse.Single.chooseChanges
#print axioms Sparse.Single.keptND
#print axioms Sparse.Single.changedBound
#print axioms Sparse.Single.changesAll
