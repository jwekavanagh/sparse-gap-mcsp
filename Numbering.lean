import Recipe

namespace Sparse.Split
open Sparse.Assembly Sparse.Fold Sparse.Affine
variable {n j K : Nat} {η α β : Type}

theorem partition (l : List α) (f : α → β) (s t : List β) (e : l.map f = s ++ t) :
    ∃ u v, l = u ++ v ∧ u.map f = s ∧ v.map f = t := by
  refine ⟨l.take s.length,l.drop s.length,(List.take_append_drop _ _).symm,?_,?_⟩
  · rw [List.map_take,e,List.take_left]
  rw [List.map_drop,e,List.drop_left]

def input (f : Fin j → Node n η) (x : Vec n) (z : η → Bool) (i : Fin j) :=
  (f i).feed x z

def reserveNode (a : Pieces n j K) (x : Vec n) (u : Fin j × Bool) :=
  credit u.2 ((design a).layer u.1 x)

def Represents (a : Pieces n j K) (f : Fin j → Node n η) (r : Recipe n η) (t : Tree j) :=
  f (root t) = head r ∧
  (∀ x z, linked (board a) (input f x z) x t) ∧
  (∀ x z y, eval (board a) (input f x z) y t = value y z r) ∧
  (∀ x, ((nodes t).map (reserveNode a x)).sum ≤ blanks r)

theorem evalHead (a : Pieces n j K) (f : Fin j → Node n η)
    (q : ∀ c, a.s c = (f c).expr) (r : Recipe n η) (t : Tree j) (e : f (root t) = head r)
    (x : Vec n) (z : η → Bool) :
    (board a).out (root t) x (input f x z (root t)) = value x z r := by
  change interpret (a.s (root t)) x ((f (root t)).feed x z) = _
  rw [q,e]
  cases r <;> rfl

theorem enumerate (a : Pieces n j K) (f : Fin j → Node n η)
    (q : ∀ c, a.s c = (f c).expr) (r : Recipe n η) (l : List (Fin j))
    (m : l.map f = listing r) :
    ∃ t : Tree j, (nodes t).map Prod.fst = l ∧ Represents a f r t := by
  induction r generalizing l with
  | plain e =>
    match l with
    | [] => contradiction
    | i::u =>
      obtain ⟨eq,z⟩ := List.cons.inj m
      have t := List.map_eq_nil_iff.mp z
      subst u
      refine ⟨.base i,rfl,eq,fun _ _ => trivial,?_,?_⟩
      · intro x v y
        change interpret (a.s i) y _ = _
        rw [q,eq];rfl
      intro x
      change credit false (simplify _ x (a.s i)) + 0 ≤ _
      rw [q,eq]
      change credit false (Fold.pure (fold _ x e)) + 0 ≤ _
      generalize fold _ x e = w
      cases w <;> exact Nat.le_refl _
  | bottom s v =>
    match l with
    | [] => contradiction
    | i::u =>
      obtain ⟨eq,z⟩ := List.cons.inj m
      have t := List.map_eq_nil_iff.mp z
      subst u
      refine ⟨.base i,rfl,eq,fun _ _ => trivial,?_,?_⟩
      · intro x w y
        change interpret (a.s i) y ((f i).feed x w) = _
        rw [q,eq];rfl
      intro x
      change credit false ((design a).layer i x) + 0 ≤ 1
      cases (design a).layer i x <;> simp [credit,bit]
  | top s g r t ih il =>
    match l with
    | [] => contradiction
    | i::u =>
      obtain ⟨eq,z⟩ := List.cons.inj m
      obtain ⟨v,w,rfl,hv,hw⟩ := partition u f (listing r) (listing t) z
      obtain ⟨l,ls,le,lk,lv,lb⟩ := ih v hv
      obtain ⟨y,ys,ye,yk,yv,yb⟩ := il w hw
      refine ⟨.join i (op g) l y,by simp [nodes,ls,ys],eq,?_,?_,?_⟩
      · intro x z
        refine ⟨?_,lk x z,yk x z⟩
        rw [evalHead a f q r l le,evalHead a f q t y ye,input,eq];rfl
      · intro x z o
        rw [eval,lv,yv]
        change interpret (a.s i) o _ = _
        rw [q,eq];rfl
      intro x
      have h : reserveNode a x (i,true) = 0 := by
        change credit true ((design a).layer i x) = 0
        cases (design a).layer i x <;> rfl
      simp only [nodes,List.map_cons,List.map_append,List.sum_cons,List.sum_append,h,
        Nat.zero_add,blanks,listing,head]
      exact Nat.add_le_add (lb x) (yb x)


abbrev Tests (n : Nat) (η : Type) := List (Elim.Expr (Fin n ⊕ η))

def register (es : Tests n η) := es.flatMap (fun e => listing (split e))

def L (es : Tests n η) := (es.map holes).sum
def T (es : Tests n η) := (es.filter fun e => decide (holes e = 0)).length

theorem trees (a : Pieces n j K) (f : Fin j → Node n η)
    (q : ∀ c, a.s c = (f c).expr) (es : Tests n η) (l : List (Fin j))
    (m : l.map f = register es) :
    ∃ ts : List (Tree j), (index ts).map Prod.fst = l ∧
      (∀ x z, ∀ t ∈ ts, linked (board a) (input f x z) x t) ∧
      (∀ x z y, (∀ t ∈ ts, eval (board a) (input f x z) y t =
        eval (board a) (input f x z) x t) → ∀ e ∈ es,
        Elim.ev (Sum.elim y z) e = Elim.ev (Sum.elim x z) e) ∧
      (∀ x, reserveFor (design a) ts x ≤ L es) := by
  induction es generalizing l with
  | nil =>
    have z : l = [] := List.map_eq_nil_iff.mp m
    subst l
    exact ⟨[],rfl,by simp,by simp,fun _ => Nat.le_refl _⟩
  | cons e es ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := partition l f (listing (split e)) (register es) m
    obtain ⟨t,eq,_,link,sem,r⟩ := enumerate a f q (split e) u hu
    obtain ⟨ts,z,k,w,c⟩ := ih v hv
    refine ⟨t::ts,?_,?_,?_,?_⟩
    · change ((nodes t ++ index ts).map Prod.fst) = _
      rw [List.map_append,eq,z]
    · intro x y
      exact List.forall_mem_cons.mpr ⟨link x y,k x y⟩
    · intro x z y hy
      obtain ⟨u,v⟩ := List.forall_mem_cons.mp hy
      rw [sem,sem,sound,sound] at u
      exact List.forall_mem_cons.mpr ⟨u,w x z y v⟩
    intro x
    change ((nodes t ++ index ts).map (reserveNode a x)).sum ≤ (holes e + L es)
    rw [List.map_append,List.sum_append,← (statistics e).1]
    exact Nat.add_le_add (r x) (c x)

theorem size (es : Tests n η) : (register es).length ≤ 2*L es + T es := by
  unfold register L T
  induction es with
  | nil => simp
  | cons e es ih =>
    have u := sizeBound e
    by_cases h : holes e = 0 <;> simp only [List.flatMap_cons,List.length_append,
      List.filter_cons,List.map_cons,List.sum_cons,decide_eq_true_eq,h,↓reduceIte,
      List.length_cons] at u ⊢ <;> omega

end Sparse.Split
#print axioms Sparse.Split.partition
#print axioms Sparse.Split.evalHead
#print axioms Sparse.Split.enumerate
#print axioms Sparse.Split.trees
#print axioms Sparse.Split.size
