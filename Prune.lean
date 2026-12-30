import Fiber

namespace Sparse.Cut
open Sparse.Elim
variable {ι : Type}

def keysOf (p : ι → Bool) (es : List (Expr ι)) := (es.flatMap leaves).filter p

theorem leafOrder (p : ι → Bool) (e : Expr ι) :
    inside (separate p e) = (leaves e).filter p := by
  induction e with
  | lit i => cases h : p i <;> simp [separate,inside,labels,leaves,h]
  | con => rfl
  | inv a ih =>
    rw [separate,leaves,← ih]
    cases separate p a <;> rfl
  | xor a b ih jh | mul a b ih jh =>
    rw [separate,(joinCost (fun _ => 0) _ _ _).1,ih,jh,leaves,List.filter_append]

theorem order (p : ι → Bool) (es : List (Expr ι)) :
    (predictions p es).map Prod.fst = keysOf p es := by
  rw [← shape]
  unfold pieces keysOf
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,List.filter_append,leafOrder,ih]

def affected (p q : ι → Bool) (e : Expr ι) := ((leaves e).filter p).any q

theorem hitBill (p q : ι → Bool) (es : List (Expr ι)) :
    (es.filter (affected p q)).length ≤ ((keysOf p es).filter q).length := by
  unfold keysOf
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    rw [List.flatMap_cons,List.filter_append,List.filter_append,List.length_append]
    cases h : affected p q e with
    | false => simp only [List.filter_cons,h,↓reduceIte,Bool.false_eq_true] <;> omega
    | true =>
      obtain ⟨i,hi,eq⟩ := List.any_eq_true.mp h
      have := List.length_pos_of_mem (List.mem_filter.mpr ⟨hi,eq⟩)
      simp only [List.filter_cons,h,↓reduceIte,List.length_cons] <;> omega

theorem hitCount (p q : ι → Bool) (es : List (Expr ι)) (prior : List ι)
    (budget : ∀ i, p i = true → q i = true → i ∈ prior)
    (n : ((predictions p es).map Prod.fst).Nodup) :
    (es.filter (affected p q)).length ≤ prior.length := by
  rw [order] at n
  apply Nat.le_trans (hitBill p q es)
  apply List.Nodup.length_le_of_subset (n.filter q)
  intro i hi
  obtain ⟨a,b⟩ := List.mem_filter.mp hi
  exact budget i (List.mem_filter.mp a).2 b

def kept (p q : ι → Bool) (es : List (Expr ι)) :=
  es.filter fun e => !(affected p q e)

def locked (p q : ι → Bool) (es : List (Expr ι)) :=
  (es.filter (affected p q)).flatMap leaves

noncomputable def unpinned (p q : ι → Bool) (es : List (Expr ι)) (i : ι) : Bool := by
  classical
  exact decide (i ∈ keysOf p (kept p q es))

theorem dropChecks {x : ι → Bool} {free : ι → Prop} {es : List (Expr ι)}
    {l : List (ι → Bool)} (f : Fiber x free es l) (p q : ι → Bool) :
    Fiber x (fun i => free i ∧ i ∉ locked p q es) (kept p q es) l := by
  constructor
  · exact fun e he => f.sat e (List.mem_filter.mp he).1
  · intro v hv fix
    have sat : ok v es := by
      intro e he
      cases h : affected p q e with
      | false => exact hv e (List.mem_filter.mpr ⟨he,by simp [h]⟩)
      | true =>
        refine (frozen e x v ?_).trans (f.sat e he)
        exact fun i hi => fix i (fun k => k.2
          (List.mem_flatMap.mpr ⟨e,List.mem_filter.mpr ⟨he,h⟩,hi⟩))
    obtain ⟨z,hz,a⟩ := f.cover _ sat (fun i hi => fix i (fun k => hi k.1))
    exact ⟨z,hz,fun i hi => a _ hi.1⟩

theorem reorder (p q : ι → Bool) (es : List (Expr ι)) :
    (keysOf p es).Perm (keysOf p (kept p q es) ++ (locked p q es).filter p) := by
  unfold keysOf kept locked
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    rw [List.flatMap_cons,List.filter_append]
    cases h : affected p q e with
    | false =>
      simp only [List.filter_cons,h,Bool.not_false,↓reduceIte,Bool.false_eq_true,
        List.flatMap_cons,List.filter_append,List.append_assoc]
      exact List.Perm.append_left _ ih
    | true =>
      simp only [List.filter_cons,h,Bool.not_true,↓reduceIte,Bool.false_eq_true,
        List.flatMap_cons,List.filter_append]
      exact (List.Perm.append_left _ ih).trans (List.perm_append_comm_assoc _ _ _)

theorem cleanKeys (p q : ι → Bool) (es : List (Expr ι))
    (n : ((predictions p es).map Prod.fst).Nodup)
    (free : ι → Prop) (policy : ∀ i, p i = true → q i = false → free i) :
    ((predictions p (kept p q es)).map Prod.fst).Nodup ∧
    ∀ i, unpinned p q es i = true → free i ∧ i ∉ locked p q es := by
  rw [order] at n ⊢
  obtain ⟨a,_,disj⟩ := List.nodup_append.mp ((reorder p q es).nodup_iff.mp n)
  refine ⟨a,?_⟩
  intro i h
  simp only [unpinned,decide_eq_true_eq] at h
  obtain ⟨mem,hp⟩ := List.mem_filter.mp h
  obtain ⟨e,he,hi⟩ := List.mem_flatMap.mp mem
  have no := (List.mem_filter.mp he).2
  have b : q i = false := by
    cases u : q i with
    | false => rfl
    | true =>
      have k : affected p q e = true := List.any_eq_true.mpr ⟨i,List.mem_filter.mpr ⟨hi,hp⟩,u⟩
      simp [k] at no
  exact ⟨policy i hp b,fun g => disj i h i (List.mem_filter.mpr ⟨g,hp⟩) rfl⟩

theorem sameTree (p q : ι → Bool) (e : Expr ι)
    (h : ∀ i ∈ leaves e, p i = q i) : separate p e = separate q e := by
  induction e with
  | lit i => simp [separate,h i (by simp [leaves])]
  | con => rfl
  | inv a ih => rw [separate,separate,ih h]
  | xor a b ih jh | mul a b ih jh =>
    rw [leaves,List.forall_mem_append] at h
    rw [separate,separate,ih h.1,jh h.2]

theorem unchangedTrees (p q : ι → Bool) (es : List (Expr ι)) :
    ∀ e ∈ kept p q es, separate (unpinned p q es) e = separate p e := by
  intro e he
  apply sameTree
  intro i hi
  have h : i ∈ (kept p q es).flatMap leaves := List.mem_flatMap.mpr ⟨e,he,hi⟩
  simp [unpinned,keysOf,h]

theorem untouched {p q : ι → Bool} {es : List (Expr ι)}
    (h : ∀ e ∈ es, separate p e = separate q e) (x : ι → Bool) :
    predictions p es = predictions q es ∧ protect p x es = protect q x es ∧
    pins p x es = pins q x es ∧
    reduced p (retain p x es) = reduced q (retain q x es) := by
  unfold predictions pins reduced retain protect
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨a,b,_,d⟩ := ih h.2
    cases z : bad x (separate q e) <;>
      simp [h.1,z,a,b,d]

theorem pruned {x : ι → Bool} {free : ι → Prop} {es : List (Expr ι)}
    {l : List (ι → Bool)} (f : Fiber x free es l) (p q : ι → Bool)
    (policy : ∀ i, p i = true → q i = false → free i)
    (prior : List ι) (budget : ∀ i, p i = true → q i = true → i ∈ prior)
    (n : ((predictions p es).map Prod.fst).Nodup)
    (M d : Nat) (small : l.length ≤ 2^M)
    (width : ∀ e ∈ es, (leaves e).length ≤ d) :
    ∃ more : List ι, more.length ≤ (prior.length+M)*d ∧
      Fiber x (fun i => free i ∧ p i = false ∧ i ∉ more)
        (reduced p (retain p x (kept p q es))) l := by
  have c := cleanKeys p q es n free policy
  obtain ⟨a,_,u,v⟩ := untouched (unchangedTrees p q es) x
  have nd := c.1
  rw [← a] at nd
  have f' := dropChecks f p q
  have k := step f' _ c.2 nd
  rw [v] at k
  have b := (losses f' _ c.2 nd M d small
    (fun e he => width e (List.mem_filter.mp he).1)).2
  rw [u] at b
  have z : (locked p q es).length ≤ prior.length * d := by
    have t := hitCount p q es prior budget n
    apply Nat.le_trans _ (Nat.mul_le_mul_right d t)
    unfold locked
    suffices ∀ s : List (Expr ι), s ⊆ es → (s.flatMap leaves).length ≤ s.length*d from
      this _ (fun _ he => (List.mem_filter.mp he).1)
    intro s
    induction s with
    | nil => simp
    | cons e s ih =>
      intro sub
      have z := width e (sub (by simp))
      have t := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      omega
  refine ⟨locked p q es ++ pins p x (kept p q es),by
    rw [List.length_append,Nat.add_mul]; omega,k.sat,?_⟩
  intro y hy fix
  have incl (i) (hi : free i ∧ p i = false ∧
      i ∉ locked p q es ++ pins p x (kept p q es)) :
      nextFree (fun j => free j ∧ j ∉ locked p q es) (unpinned p q es) x (kept p q es) i := by
    simp only [List.mem_append,not_or] at hi
    exact ⟨⟨hi.1,hi.2.2.1⟩,by simp [unpinned,keysOf,hi.2.1],by rw [u];exact hi.2.2.2⟩
  obtain ⟨w,hw,g⟩ := k.cover _ hy (fun i hi => fix i (fun e => hi (incl i e)))
  exact ⟨w,hw,fun i hi => g i (incl i hi)⟩

end Sparse.Cut
#print axioms Sparse.Cut.leafOrder
#print axioms Sparse.Cut.order
#print axioms Sparse.Cut.hitBill
#print axioms Sparse.Cut.hitCount
#print axioms Sparse.Cut.dropChecks
#print axioms Sparse.Cut.reorder
#print axioms Sparse.Cut.cleanKeys
#print axioms Sparse.Cut.sameTree
#print axioms Sparse.Cut.unchangedTrees
#print axioms Sparse.Cut.untouched
#print axioms Sparse.Cut.pruned
