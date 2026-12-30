import Assembly

namespace Sparse.Assembly
open Sparse.Affine Sparse.Name Sparse.Neighborhood Sparse.Specialize
variable {n j K D M L T e loss : Nat} {b : Board n j K} {p : Profile b} {α : Type}

def ordinary (b : Board n j K) := ((List.finRange n).filter b.ord).length
def visible (b : Board n j K) := (List.finRange n).filter fun i => !(b.ord i)

def sample (d : Design b p) (ts : List (Tree j)) (v : Vec n) (h : Fin j → Bool)
    (pins : List (Fin n)) : Sample n :=
  ⟨v,ts.map (compile d h v),
    (((List.finRange n).filter p.internal) ++ pins ++ visible b).map lit⟩

def Cover (b : Board n j K) (ts : List (Tree j)) (v : Vec n) (h : Fin j → Bool)
    (pins : List (Fin n)) (M : Nat) :=
  ∃ l : List (Vec n), l.length ≤ 2^M ∧ ∀ y : Vec n,
    (∀ i, b.ord i = false ∨ i ∈ pins → y i = v i) →
    (∀ t ∈ ts, eval b h y t = eval b h v t) → y ∈ l

theorem asFiber (ts : List (Tree j)) (v : Vec n) (h : Fin j → Bool)
    (pins : List (Fin n)) (cv : Cover b ts v h pins M)
    (links : ∀ t ∈ ts, linked b h v t) : Fiber b v h pins M := by
  obtain ⟨l,k,a⟩ := cv
  refine ⟨l,k,fun y f w => a y f ?_⟩
  intro t ht
  exact (liftTree b h v y w t (links t ht)).trans
    (liftTree b h v v (fun _ => rfl) t (links t ht)).symm

theorem smallSample (d : Design b p) (ts : List (Tree j)) (v : Vec n) (h : Fin j → Bool)
    (pins : List (Fin n)) (cv : Cover b ts v h pins M) :
    Small (sample d ts v h pins) M := by
  obtain ⟨l,k,a⟩ := cv
  refine ⟨l,k,?_⟩
  intro y hy eq
  have fix (i) (hi : p.internal i = true ∨ i ∈ pins ∨ b.ord i = false) : y i = v i := by
    apply hy (lit i)
    apply List.mem_map_of_mem
    simp [visible]
    exact hi
  apply a y
  · intro i hi
    exact fix i (.inr hi.symm)
  intro t ht
  have u (c) : sameFixed b p c y v := by
    intro i hi out
    apply fix
    by_cases r : p.internal i = true
    · exact .inl r
    by_cases s : b.ord i = false
    · exact .inr (.inr s)
    exact False.elim (out (by simp [exterior,useAt,r,s,hi]))
  have z : output y (compile d h v t) = output v (compile d h v t) :=
    eq _ (List.mem_map_of_mem ht)
  rw [transfer d h v y u,transfer d h v v (fun _ _ _ _ => rfl)] at z
  exact z

theorem lengthAll (d : Design b p) (ts : List (Tree j)) (v : Vec n) (h : Fin j → Bool) :
    lengthBudget (ts.map (compile d h v)) = (index ts).length := by
  unfold lengthBudget index
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,(ready d h v t).2,ih,
      List.flatMap_cons,List.length_append]

theorem visits (d : Design b p) (ts : List (Tree j)) (perm : spans ts)
    (ed : α → List (Fin n)) (inc : ∀ t i, i ∈ ed t → (readers b i).length ≤ D) :
    Incidence (charges d ts) ed D := by
  intro t i hi
  have u := (List.Perm.filter (fun c => decide (i ∈ b.sites c)) perm).length_eq
  rw [List.filter_map,List.length_map] at u
  unfold charges
  rw [List.filter_map,List.length_map]
  exact Nat.le_trans (Nat.le_of_eq u) (inc t i hi)

def reserveFor (d : Design b p) (ts : List (Tree j)) (v : Vec n) :=
  ((index ts).map fun a => credit a.2 (d.layer a.1 v)).sum

theorem validSample (d : Design b p) (ts : List (Tree j)) (v : Vec n) (h : Fin j → Bool)
    (pins : List (Fin n)) (cv : Cover b ts v h pins M) (perm : spans ts)
    (r : reserveFor d ts v ≤ L) (size : j ≤ T+loss) :
    fitsAt (sample d ts v h pins) K M L T loss := by
  refine ⟨smallSample d ts v h pins cv,?_,?_,?_⟩
  · intro z hz
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
    exact (ready d h v t).1
  · change (rates K v (ts.map (compile d h v))).reserve ≤ L
    rw [flatten _ _ _ _ Rate.reserve (fun _ _ => rfl) rfl]
    exact r
  · change lengthBudget (ts.map (compile d h v)) ≤ _
    rw [lengthAll]
    have u := List.Perm.length_eq perm
    rw [List.length_map,List.length_finRange] at u
    exact Nat.le_trans (Nat.le_of_eq u) size


def localError (q : Law α) (ed : α → List (Fin n)) (j K D e : Nat) :=
  j*(K*e) + K*(D*q.M (fun t => (ed t).length))

theorem readTwiceTrees {f : Law (Vec n)} {q : Law α} {raw : α → Vec n}
    (fair : Name.Fair f) (same : mass f = mass q) (pos : 0 < mass q)
    (law : Name.Close f q raw (radius K*K) e)
    (small : e * 2^(radius K*K+1) ≤ mass q)
    (d : Design b p) (ts : List (Tree j)) (perm : spans ts)
    (v : α → Vec n) (h : α → Fin j → Bool)
    (pins ed : α → List (Fin n))
    (cover : ∀ a, Cover b ts (v a) (h a) (pins a) M)
    (links : ∀ a, ∀ t ∈ ts, linked b (h a) (v a) t)
    (agree : ∀ a i, i ∉ ed a → v a i = raw a i)
    (inc : ∀ a i, i ∈ ed a → (readers b i).length ≤ D)
    (r : ∀ a, reserveFor d ts (v a) ≤ L) (size : j ≤ T+loss)
    (netLoss : 2 * localError q ed j K D e ≤ mass q * loss)
    (space : mass q*j + errorBudget q pins ed M D K + q.M (fun a => (pins a).length) +
      localError q ed j K D e ≤ mass q * (T+loss)) :
    6*ordinary b ≤ 3*L+12*T+6*M+18*loss := by
  have count : ordinary b + (visible b).length = n := by
    unfold ordinary visible;rw [Sparse.partition,List.length_finRange]
  have est := readBound fair same pos law small b p v h pins ed
    (fun a => asFiber ts _ _ _ (cover a) (links a)) agree inc
    (fun a => sample d ts (v a) (h a) (pins a)) (charges d ts) (visits d ts perm ed inc)
    (fun a => (prices d (h a) (v a) ts perm).1)
    (fun a => (prices d (h a) (v a) ts perm).2.1)
    (fun a => (prices d (h a) (v a) ts perm).2.2) (visible b).length
    (by intro a; simp [sample,inner,Nat.add_assoc])
    (fun a => validSample d ts _ _ _ (cover a) perm (r a) size)
    (by
      have t := List.Perm.length_eq perm
      rw [List.length_map,List.length_finRange] at t
      simpa only [penalty,charges,List.length_map,t,localError] using netLoss)
    (by simpa only [penalty,fees,List.length_map,List.length_finRange,localError] using space)
  omega

end Sparse.Assembly
#print axioms Sparse.Assembly.asFiber
#print axioms Sparse.Assembly.smallSample
#print axioms Sparse.Assembly.lengthAll
#print axioms Sparse.Assembly.visits
#print axioms Sparse.Assembly.validSample
#print axioms Sparse.Assembly.readTwiceTrees
