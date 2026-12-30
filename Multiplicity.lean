import First

namespace Sparse.Cut
open Sparse.Elim Sparse.Pack
variable {ι : Type}

abbrev Record (ι : Type) := List (ι × Bool)
def fits (v : ι → Bool) (r : Record ι) := ∀ z ∈ r, v z.1 = z.2

def choice (x : ι → Bool) : Piece ι → Record ι → Prop
  | .plain _, r => r = []
  | .priv a d, r => ∃ u, Elim.read x a u = Elim.read x a (vals x a d) ∧ r = pairs a d u

def choices (x : ι → Bool) : List (Piece ι) → Record ι → Prop
  | [], r => r = []
  | s::ss, r => ∃ a b, choice x s a ∧ choices x ss b ∧ r = a ++ b

theorem base (x : ι → Bool) (s : Piece ι) : ∃ r, choice x s r := by
  cases s with
  | plain => exact ⟨[],rfl⟩
  | priv a d => exact ⟨_,vals x a d,rfl,rfl⟩

theorem realizes (x y : ι → Bool) (ss : List (Piece ι)) (r : Record ι)
    (c : choices x ss r) :
    r.map Prod.fst = ss.flatMap inside ∧
    (fits y r → ∀ s ∈ ss, value x y s = value x x s) := by
  induction ss generalizing r with
  | nil => rw [choices] at c; subst r; simp
  | cons s ss ih =>
    obtain ⟨a,b,h,k,rfl⟩ := c
    obtain ⟨hb,eb⟩ := ih b k
    have head : a.map Prod.fst = inside s ∧ (fits y a → value x y s = value x x s) := by
      cases s with
      | plain => rw [choice] at h; subst a; exact ⟨rfl,fun _ => rfl⟩
      | priv t d =>
        obtain ⟨u,e,rfl⟩ := h
        exact ⟨keys t d _,fun f => by rw [value,(assignment t d u y).mp f]; exact e⟩
    refine ⟨by rw [List.map_append,head.1,hb,List.flatMap_cons],?_⟩
    intro f
    rw [fits,List.forall_mem_append] at f
    exact List.forall_mem_cons.mpr ⟨head.2 f.1,eb f.2⟩

def covers (x : ι → Bool) (ss : List (Piece ι)) (l : List (ι → Bool)) :=
  ∀ r, choices x ss r → ∃ v ∈ l, fits v r

noncomputable def bad (x : ι → Bool) (s : Piece ι) : Bool := by
  classical
  exact decide (¬ rigid x s)

theorem halves (x : ι → Bool) (s : Piece ι) (h : bad x s = true) :
    ∃ p : (ι → Bool) → Bool, ∀ b, ∃ r, choice x s r ∧ ∀ v, fits v r → p v = b := by
  classical
  simp only [bad,decide_eq_true_eq] at h
  cases s with
  | plain => exact False.elim (h trivial)
  | priv a d =>
    unfold rigid Unique at h
    obtain ⟨u,hu⟩ := Classical.not_forall.mp h
    have eq := Classical.byContradiction fun n => hu (fun g => False.elim (n g))
    have ne : u ≠ vals x a d := fun e => hu (fun _ => e)
    refine ⟨fun v => decide (vals v a d = vals x a d),?_⟩
    intro b
    cases b with
    | false =>
      exact ⟨pairs a d u,⟨u,eq,rfl⟩,fun v f => by
        simp [(assignment a d u v).mp f,ne]⟩
    | true =>
      exact ⟨pairs a d (vals x a d),⟨_,rfl,rfl⟩,fun v f => by
        simp [(assignment a d _ v).mp f]⟩

theorem multiplicity (x : ι → Bool) (ss : List (Piece ι)) (l : List (ι → Bool))
    (h : covers x ss l) : 2^(ss.filter (bad x)).length ≤ l.length := by
  induction ss generalizing l with
  | nil =>
    obtain ⟨v,hv,_⟩ := h [] rfl
    exact List.length_pos_of_mem hv
  | cons s ss ih =>
    have sub (p : (ι → Bool) → Bool) (r : Record ι) (c : choice x s r)
        (hp : ∀ v, fits v r → p v = true) : covers x ss (l.filter p) := by
      intro a ha
      obtain ⟨v,hv,f⟩ := h (r++a) ⟨r,a,c,ha,rfl⟩
      rw [fits,List.forall_mem_append] at f
      exact ⟨v,List.mem_filter.mpr ⟨hv,hp v f.1⟩,f.2⟩
    cases e : bad x s with
    | false =>
      obtain ⟨r,c⟩ := base x s
      have k := ih _ (sub (fun _ => true) r c (by simp))
      simpa [e] using Nat.le_trans k (List.length_filter_le _ _)
    | true =>
      obtain ⟨p,hp⟩ := halves x s e
      obtain ⟨r,c,f⟩ := hp true
      obtain ⟨a,d,g⟩ := hp false
      have i := ih _ (sub p r c f)
      have j := ih _ (sub (fun v => !(p v)) a d (fun v hv => by simp [g v hv]))
      have := Sparse.partition l p
      simp only [List.filter_cons,e,ite_true,List.length_cons,Nat.pow_succ]
      omega

def pieces (p : ι → Bool) (es : List (Expr ι)) := es.map (separate p)

theorem shape (p : ι → Bool) (es : List (Expr ι)) :
    (pieces p es).flatMap inside = (predictions p es).map Prod.fst := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold pieces predictions at *
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,List.map_append,
      (localBill _ (fun _ => 0)).1,ih]

theorem privateKey (p : ι → Bool) (es : List (Expr ι)) (i : ι)
    (h : i ∈ (predictions p es).map Prod.fst) : p i = true := by
  let f := fun i => if p i then 0 else 1
  have k := part _ i f h
  rw [(accounting _ _ _).1] at k
  have z : (fun j => if p j then f j else 0) = fun _ => 0 := by
    funext j; cases e : p j <;> simp [f,e]
  rw [z] at k
  cases e : p i with
  | true => rfl
  | false =>
    simp [bill,show weight (fun _ : ι => 0) = fun _ => 0 from funext zeroWeight,
      nilCost,f,e] at k

theorem project (p x : ι → Bool) (es : List (Expr ι)) (l : List (ι → Bool))
    (n : ((predictions p es).map Prod.fst).Nodup) (h : ok x es)
    (catalog : ∀ y, ok (mix p x y) es → mix p x y ∈ l) :
    2^((pieces p es).filter (bad x)).length ≤ l.length := by
  apply multiplicity
  intro r c
  have a := (realizes x x _ _ c).1.trans (shape p es)
  obtain ⟨y,hy⟩ := install id r (by rw [a]; exact n)
  have sat : ok (mix p x y) es := by
    intro e he
    rw [← semantics,(realizes x y _ _ c).2 hy _ (List.mem_map_of_mem he),semantics,
      show mix p x x = x by funext j; simp [mix]]
    exact h e he
  refine ⟨_,catalog y sat,?_⟩
  intro z hz
  have t := privateKey p es z.1 (by rw [← a]; exact List.mem_map_of_mem hz)
  simp only [mix,t,↓reduceIte]
  exact hy z hz

theorem exceptions {m w M} (t : Chain (Source m w)) (x : Fin m → Bool) (z : Fin w → Bool)
    (a : Wire t → Bool) (h : Solves t (feed x z) a)
    (l : List (Fin m → Bool)) (catalog : ∀ y, Accept (eval t) y → y ∈ l)
    (small : l.length ≤ 2^M) :
    ((pieces (first t) (forest t)).filter (bad (env t x z a))).length ≤ M := by
  let v := env t x z a
  have sat : ok v (forest t) := (equations _ _).mpr h
  let ls := l.map (fun y => env t y z a)
  have cap : ls.length ≤ 2^M := by simpa [ls] using small
  have cover : ∀ y, ok (mix (first t) v y) (forest t) → mix (first t) v y ∈ ls := by
    intro y hy
    let b := mix (first t) v y
    let u := fun i => b (.inl (.inl i))
    have e : env t u z a = b := by
      funext j
      match j with
      | .inl (.inl _) | .inl (.inr (.inl _)) | .inl (.inr (.inr _)) | .inr _ => rfl
    change ok b _ at hy
    rw [← e] at hy
    have g := (graph t (feed u z) a).mp ((equations _ _).mp hy)
    exact List.mem_map.mpr ⟨u,catalog u ⟨z,g.1⟩,e⟩
  have k := Nat.le_trans (project _ _ _ _ (distinct t) sat cover) cap
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp k

end Sparse.Cut
#print axioms Sparse.Cut.base
#print axioms Sparse.Cut.realizes
#print axioms Sparse.Cut.halves
#print axioms Sparse.Cut.multiplicity
#print axioms Sparse.Cut.shape
#print axioms Sparse.Cut.privateKey
#print axioms Sparse.Cut.project
#print axioms Sparse.Cut.exceptions
