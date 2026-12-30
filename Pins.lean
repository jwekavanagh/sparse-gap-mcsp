import Multiplicity

namespace Sparse.Cut
open Sparse.Elim Sparse.Pack
variable {ι : Type}

def leaves : Expr ι → List ι
  | .lit i => [i]
  | .con _ => []
  | .inv a => leaves a
  | .mul a b | .xor a b => leaves a ++ leaves b

theorem countLeaves (e : Expr ι) : (leaves e).length = weight (fun _ => 1) e := by
  induction e <;> simp_all [leaves,weight]

theorem frozen (e : Expr ι) (x v : ι → Bool)
    (h : ∀ i ∈ leaves e, v i = x i) : ev v e = ev x e := by
  induction e with
  | lit i => exact h i (by simp [leaves])
  | con => rfl
  | inv e ih => exact congrArg Bool.not (ih h)
  | mul a b ih jh | xor a b ih jh =>
    rw [leaves,List.forall_mem_append] at h
    simp only [ev,ih h.1,jh h.2]

noncomputable def recordAt (x v : ι → Bool) (s : Piece ι) : Record ι :=
  if bad x s then (inside s).map (fun i => (i,x i))
  else (writes s).map (fun z => (z.1,ev v z.2))

theorem recordKeys (x v : ι → Bool) (s : Piece ι) :
    (recordAt x v s).map Prod.fst = inside s := by
  unfold recordAt
  split
  · simp [Function.comp_def]
  · rw [List.map_map]; exact (localBill s (fun _ => 0)).1

theorem unchanged (x y v : ι → Bool) (s : Piece ι)
    (h : ∀ i ∈ inside s, y i = x i) : value v y s = value v x s := by
  cases s with
  | plain => rfl
  | priv a d =>
    have z : vals y a d = vals x a d := by
      apply (assignment a d _ y).mp
      intro u hu
      have k : u.1 ∈ inside (.priv a d) := by
        rw [inside,← keys a d (vals x a d)]
        exact List.mem_map_of_mem hu
      rw [h _ k]
      exact (assignment a d _ x).mpr rfl u hu
    rw [value,value,z]

theorem replayOne (p x v y : ι → Bool) (e : Expr ι) (h : ev x e = true)
    (r : fits y (recordAt x v (separate p e)))
    (pin : bad x (separate p e) = true → ∀ i ∈ leaves e, v i = x i)
    (keep : bad x (separate p e) = false → ok v (guards (separate p e))) :
    ev (mix p v y) e = true := by
  rw [← semantics]
  cases k : bad x (separate p e) with
  | true =>
    simp only [recordAt,k,↓reduceIte,fits,List.forall_mem_map] at r
    rw [unchanged x y v _ r,semantics]
    refine (frozen e x _ ?_).trans h
    intro i hi
    simp [mix,pin k i hi]
  | false =>
    simp only [recordAt,k,Bool.false_eq_true,↓reduceIte,fits,List.forall_mem_map] at r
    exact localSound _ _ _ (keep k) r

noncomputable def protect (p x : ι → Bool) (es : List (Expr ι)) :=
  es.filter fun e => bad x (separate p e)
noncomputable def retain (p x : ι → Bool) (es : List (Expr ι)) :=
  es.filter fun e => !(bad x (separate p e))
noncomputable def pins (p x : ι → Bool) (es : List (Expr ι)) :=
  (protect p x es).flatMap leaves

theorem sample (p x : ι → Bool) (es : List (Expr ι)) (h : ok x es) :
    ok x (reduced p (retain p x es)) ∧ follows x x (predictions p (retain p x es)) := by
  apply exactOn
  · exact fun e he => h e (List.mem_filter.mp he).1
  · intro e he
    have z := (List.mem_filter.mp he).2
    simpa [bad] using z

theorem replay (p x v : ι → Bool) (es : List (Expr ι)) (h : ok x es)
    (n : ((predictions p es).map Prod.fst).Nodup)
    (pin : ∀ i ∈ pins p x es, v i = x i)
    (keep : ok v (reduced p (retain p x es))) :
    ∃ y, ok (mix p v y) es ∧ follows v y (predictions p (retain p x es)) := by
  let rs := fun e => recordAt x v (separate p e)
  have z : ((es.flatMap rs).map Prod.fst).Nodup := by
    suffices ∀ l : List (Expr ι), (l.flatMap rs).map Prod.fst = (predictions p l).map Prod.fst by
      rw [this]; exact n
    intro l
    induction l with
    | nil => rfl
    | cons e l ih =>
      unfold predictions at *
      rw [List.flatMap_cons,List.flatMap_cons,List.map_append,List.map_append,ih]
      exact congrArg (fun t => t ++ _) ((recordKeys _ _ _).trans (localBill _ (fun _ => 0)).1.symm)
  obtain ⟨y,hy⟩ := install id _ z
  have r (e) (he : e ∈ es) : fits y (recordAt x v (separate p e)) :=
    fun t ht => hy t (List.mem_flatMap.mpr ⟨e,he,ht⟩)
  refine ⟨y,?_,?_⟩
  · intro e he
    apply replayOne p x v y e (h e he) (r e he)
    · exact fun b i hi => pin i (List.mem_flatMap.mpr ⟨e,List.mem_filter.mpr ⟨he,b⟩,hi⟩)
    · exact fun b t ht => keep t (List.mem_flatMap.mpr
        ⟨e,List.mem_filter.mpr ⟨he,by simp [b]⟩,ht⟩)
  · intro t ht
    obtain ⟨e,he,h'⟩ := List.mem_flatMap.mp ht
    obtain ⟨he,b⟩ := List.mem_filter.mp he
    have k := r e he
    simp only [Bool.not_eq_true'] at b
    simp only [recordAt,b,Bool.false_eq_true,↓reduceIte,fits,List.forall_mem_map] at k
    exact k t h'

theorem protectedCount (p x : ι → Bool) (es : List (Expr ι)) :
    (protect p x es).length = ((pieces p es).filter (bad x)).length := by
  simp [pieces,protect,List.filter_map,Function.comp_def]

theorem pinCost (p x : ι → Bool) (es : List (Expr ι)) (d : Nat)
    (bound : ∀ e ∈ es, (leaves e).length ≤ d) :
    (pins p x es).length ≤ (protect p x es).length * d := by
  suffices ∀ l : List (Expr ι), l ⊆ es → (l.flatMap leaves).length ≤ l.length*d from
    this (protect p x es) (fun _ he => (List.mem_filter.mp he).1)
  intro l
  induction l with
  | nil => simp
  | cons e l ih =>
    intro sub
    have a := bound e (sub (by simp))
    have b := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem width (t : Chain ι) (K : Nat) (packed : Packed K t) :
    ∀ e ∈ forest t, (leaves e).length ≤ 2*K+1 := by
  intro e he
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
  have b := boundDemands t K packed Sum.inl Sum.inr c hc
  rw [countLeaves]
  have u := areaLeaves (equation c)
  have a : area (equation c) ≤ area c.rhs + 1 := by
    cases c with
    | mk target rhs => cases target <;> simp [equation,area]
  omega

variable {m w : Nat}

theorem protectedLift (t : Chain (Source m w)) (x : Fin m → Bool) (z : Fin w → Bool)
    (a : Wire t → Bool) (h : Solves t (feed x z) a)
    (u : Fin m → Bool) (b : Wire t → Bool)
    (pin : ∀ i ∈ pins (first t) (env t x z a) (forest t), env t u z b i = env t x z a i)
    (sat : ok (env t u z b) (reduced (first t) (retain (first t) (env t x z a) (forest t)))) :
    ∃ y, eval t (feed y z) = true ∧ b = trace t (feed y z) ∧
      (∀ i, reads t i ≠ 1 → y i = u i) ∧
      follows (env t u z b) (env t y z b)
        (predictions (first t) (retain (first t) (env t x z a) (forest t))) := by
  obtain ⟨j,hj,f⟩ := replay _ _ _ _ ((equations _ _).mpr h) (distinct t) pin sat
  let v := mix (first t) (env t u z b) j
  let y := fun i => v (.inl (.inl i))
  have e : v = env t y z b := by
    funext i
    match i with
    | .inl (.inl _) | .inl (.inr (.inl _)) | .inl (.inr (.inr _)) | .inr _ => rfl
  change ok v _ at hj
  rw [e] at hj
  have g := (graph t (feed y z) b).mp ((equations _ _).mp hj)
  refine ⟨y,g.1,g.2,?_,?_⟩
  · intro i hi
    simp [y,v,mix,first,hi,env,feed]
  · intro r hr
    rw [← e]
    have k := privateKey (first t) _ r.1 (List.mem_map_of_mem hr)
    simp [v,mix,k,f _ hr]

theorem firstLoss {M K} (t : Chain (Source m w)) (packed : Packed K t)
    (x : Fin m → Bool) (z : Fin w → Bool) (a : Wire t → Bool)
    (h : Solves t (feed x z) a) (l : List (Fin m → Bool))
    (catalog : ∀ y, Accept (eval t) y → y ∈ l) (small : l.length ≤ 2^M) :
    (pins (first t) (env t x z a) (forest t)).length ≤ M * (2*K+1) ∧
    ok (env t x z a) (reduced (first t) (retain (first t) (env t x z a) (forest t))) ∧
    follows (env t x z a) (env t x z a)
      (predictions (first t) (retain (first t) (env t x z a) (forest t))) := by
  refine ⟨Nat.le_trans (pinCost _ _ _ _ (width t K packed)) ?_,
    sample _ _ _ ((equations _ _).mpr h)⟩
  rw [protectedCount]
  exact Nat.mul_le_mul_right _ (exceptions t x z a h l catalog small)

end Sparse.Cut
#print axioms Sparse.Cut.countLeaves
#print axioms Sparse.Cut.frozen
#print axioms Sparse.Cut.recordKeys
#print axioms Sparse.Cut.unchanged
#print axioms Sparse.Cut.replayOne
#print axioms Sparse.Cut.sample
#print axioms Sparse.Cut.replay
#print axioms Sparse.Cut.protectedCount
#print axioms Sparse.Cut.pinCost
#print axioms Sparse.Cut.width
#print axioms Sparse.Cut.protectedLift
#print axioms Sparse.Cut.firstLoss
