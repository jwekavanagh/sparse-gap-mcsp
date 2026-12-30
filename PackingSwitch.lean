import Neighborhood

namespace Sparse.Neighborhood
open Sparse.Affine Sparse.Switch
variable {n j K : Nat}

def check (b : Board n j K) (h : Fin j → Bool) (c : Fin j) : Test (Fin n) where
  sees i := i ∈ b.sites c
  out x := b.out c x (h c)
  localize x y eq := congrFun (b.loc c x y eq) _

def fixedTest (i : Fin n) : Test (Fin n) where
  sees r := r = i
  out x := x i
  localize _ _ eq := eq i rfl

def fixedSites (b : Board n j K) (pins : List (Fin n)) :=
  pins ++ ((List.finRange n).filter fun i => !b.ord i)

def tests (b : Board n j K) (h : Fin j → Bool) (pins : List (Fin n)) :=
  (List.finRange j).map (check b h) ++ (fixedSites b pins).map fixedTest

def Fiber (b : Board n j K) (v : Vec n) (h : Fin j → Bool) (pins : List (Fin n))
    (M : Nat) :=
  ∃ l : List (Vec n), l.length ≤ 2^M ∧ ∀ y : Vec n,
    (∀ i, b.ord i = false ∨ i ∈ pins → y i = v i) →
    (∀ c, b.out c y (h c) = b.out c v (h c)) → y ∈ l

theorem apartSwitch (b : Board n j K) (h : Fin j → Bool) (pins : List (Fin n))
    (c d : Fin j) (e : meet b c d = false) (s t : Vec n)
    (a : allowed b c s) (u : allowed b d t) : apart (tests b h pins) s t := by
  have sep (z : Fin j) (k : z ∈ near b d) (l : z ∈ near b c) : False := by
    have m := (conflict b c d).mpr ⟨z,k,l⟩
    rw [e] at m;contradiction
  have dis (i) (hi : s i = true) : t i = false := by
    cases k : t i with
    | false => rfl
    | true =>
      exact False.elim (sep d (by simp [near])
        ((adjacent _ _ _).mpr (.inr ⟨i,(a i hi).1,(a i hi).2,(u i k).1⟩)))
  refine ⟨dis,?_⟩
  rintro f hf ⟨i,hi,ei⟩ ⟨r,hr,er⟩
  rcases List.mem_append.mp hf with m|m
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
    exact sep z ((adjacent _ _ _).mpr (.inr ⟨r,(u r er).1,(u r er).2,hr⟩))
      ((adjacent _ _ _).mpr (.inr ⟨i,(a i ei).1,(a i ei).2,hi⟩))
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
  change i = z at hi
  change r = z at hr
  subst i;subst r;rw [dis z ei] at er;contradiction

theorem inside (b : Board n j K) (c : Fin j) (i : Fin n) (hi : i ∈ b.sites c) :
    i ∈ patch b c := List.mem_flatMap.mpr ⟨c,by simp [near],hi⟩

theorem matched (b : Board n j K) (v : Vec n) (h : Fin j → Bool) (pins : List (Fin n))
    (M : Nat) (fib : Fiber b v h pins M)
    (cs : List (Fin j)) (pair : cs.Pairwise (fun c d => meet b c d = false))
    (a : Fin j → Vec n) (good : ∀ c ∈ cs, fires b c (a c))
    (ok : ∀ c ∈ cs, ∀ i ∈ patch b c, v i = a c i ∧ (b.ord i = true → i ∉ pins)) :
    cs.length ≤ M := by
  obtain ⟨l,sz,cover⟩ := fib
  refine extract cs (meet b) (tests b h pins) v l M pair (allowed b) ?_
    (fun c _ d _ => apartSwitch b h pins c d) ?_ sz
  · intro c hc
    obtain ⟨s,u,on,keep⟩ := good c hc v (fun i hi => (ok c hc i hi).1) h
    refine ⟨s,u,on,?_⟩
    intro f hf
    rcases List.mem_append.mp hf with m|m
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
      exact keep z
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
    have z : s i = false := by
      cases e : s i with
      | false => rfl
      | true =>
        have y := u i e
        rcases List.mem_append.mp hi with t|t
        · exact False.elim ((ok c hc i (inside b c i y.1)).2 y.2 t)
        simp [y.2] at t
    simp [fixedTest,change,z]
  · intro y hy
    apply cover y
    · intro i hi
      have m : i ∈ fixedSites b pins := by
        rcases hi with t|t <;> simp [fixedSites,t]
      exact hy (fixedTest i) (List.mem_append.mpr (.inr (List.mem_map_of_mem m)))
    · intro c
      exact hy (check b h c) (List.mem_append.mpr (.inl (List.mem_map_of_mem (List.mem_finRange c))))

theorem spread (b : Board n j K) (cs : List (Fin j))
    (pair : cs.Pairwise (fun c d => meet b c d = false)) (i : Fin n) :
    (cs.filter fun c => decide (i ∈ patch b c)).length ≤ (readers b i).length := by
  let xs := cs.filter fun c => decide (i ∈ patch b c)
  have witness (c) (hc : c ∈ xs) : ∃ d ∈ near b c, i ∈ b.sites d :=
    List.mem_flatMap.mp (of_decide_eq_true (List.mem_filter.mp hc).2)
  let f := fun c => if h : c ∈ xs then Classical.choose (witness c h) else c
  have spec (c) (hc : c ∈ xs) : f c ∈ near b c ∧ i ∈ b.sites (f c) := by
    simp only [f,dite_eq_left hc];exact Classical.choose_spec (witness _ hc)
  have nd : (xs.map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (pair.filter _)
    intro c d hc hd e eq
    have z := (conflict b c d).mpr ⟨f d,(spec d hd).1,eq ▸ (spec c hc).1⟩
    rw [e] at z;contradiction
  have sub : xs.map f ⊆ readers b i := by
    intro d hd
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    exact (sees _ _ _).mpr (spec c hc).2
  simpa [xs] using nd.length_le_of_subset sub

theorem trim (b : Board n j K) (cs : List (Fin j))
    (pair : cs.Pairwise (fun c d => meet b c d = false)) (ed : List (Fin n))
    (D : Nat) (inc : ∀ i ∈ ed, (readers b i).length ≤ D) :
    ∃ ys : List (Fin j), ys ⊆ cs ∧ ys.Pairwise (fun c d => meet b c d = false) ∧
      (∀ c ∈ ys, ∀ i ∈ patch b c, i ∉ ed) ∧ cs.length ≤ ys.length + D*ed.length := by
  induction ed generalizing cs with
  | nil => exact ⟨cs,fun _ h => h,pair,by simp⟩
  | cons i ed ih =>
    let p := fun c => decide (i ∈ patch b c)
    let zs := cs.filter fun c => !(p c)
    obtain ⟨ys,sub,m,k,h⟩ := ih zs (pair.filter _) (List.forall_mem_cons.mp inc).2
    refine ⟨ys,fun _ u => (List.mem_filter.mp (sub u)).1,m,?_,?_⟩
    · intro c hc r hr he
      rcases List.mem_cons.mp he with rfl|t
      · have y := (List.mem_filter.mp (sub hc)).2
        simp [p,hr] at y
      exact k c hc r hr t
    · have e : (cs.filter p).length ≤ D := Nat.le_trans (spread b cs pair i) (inc i (by simp))
      have z : (cs.filter p).length + zs.length = cs.length := Sparse.partition cs p
      rw [List.length_cons,Nat.mul_succ]
      omega

theorem afterEdits (b : Board n j K) (v raw : Vec n) (h : Fin j → Bool)
    (pins ed : List (Fin n)) (M D : Nat) (fib : Fiber b v h pins M)
    (agree : ∀ i, i ∉ ed → v i = raw i) (inc : ∀ i ∈ ed, (readers b i).length ≤ D)
    (cs : List (Fin j)) (pair : cs.Pairwise (fun c d => meet b c d = false))
    (a : Fin j → Vec n) (good : ∀ c ∈ cs, fires b c (a c))
    (ok : ∀ c ∈ cs, ∀ i ∈ patch b c, raw i = a c i) :
    cs.length ≤ M + 2*pins.length + D*ed.length := by
  obtain ⟨ys,s,p,t,l⟩ := trim b cs pair ed D inc
  obtain ⟨zs,u,r,y,z⟩ := trim b ys p (pins.filter b.ord) 2
    (fun i hi => b.twice i (List.mem_filter.mp hi).2)
  have m := matched b v h pins M fib zs r a (fun c hc => good c (s (u hc))) (by
    intro c hc i hi
    exact ⟨(agree i (t c (u hc) i hi)).trans (ok c (s (u hc)) i hi),
      fun ho hp => y c hc i hi (List.mem_filter.mpr ⟨hp,ho⟩)⟩)
  have f := List.length_filter_le b.ord pins
  omega

end Sparse.Neighborhood
#print axioms Sparse.Neighborhood.apartSwitch
#print axioms Sparse.Neighborhood.inside
#print axioms Sparse.Neighborhood.matched
#print axioms Sparse.Neighborhood.spread
#print axioms Sparse.Neighborhood.trim
#print axioms Sparse.Neighborhood.afterEdits
