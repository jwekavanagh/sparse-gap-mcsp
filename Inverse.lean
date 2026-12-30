import Separate

namespace Sparse.Cut
open Sparse.Elim Sparse.Pack
variable {ι : Type}

def equation (c : Check ι) : Expr ι :=
  match c.target with
  | none => c.rhs
  | some i => .inv (.xor c.rhs (.lit i))

theorem equations (cs : List (Check ι)) (x : ι → Bool) :
    ok x (cs.map equation) ↔ Meets x cs := by
  unfold ok Meets
  rw [List.forall_mem_map]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro _
  cases c with
  | mk t e =>
    cases t with
    | none => rfl
    | some i => simp [equation,ev,push]

def guards : Piece ι → List (Expr ι)
  | .plain e => [e]
  | .priv a _ => tests a (.con true)

def writes : Piece ι → List (ι × Expr ι)
  | .plain _ => []
  | .priv a d => pairs a d (solve a (.con true))

def rigid (x : ι → Bool) : Piece ι → Prop
  | .plain _ => True
  | .priv a d => Unique x a (vals x a d)

def follows (x y : ι → Bool) (bs : List (ι × Expr ι)) :=
  ∀ z ∈ bs, y z.1 = ev x z.2

theorem localSound (s : Piece ι) (x y : ι → Bool) (h : ok x (guards s))
    (b : follows x y (writes s)) : value x y s = true := by
  cases s with
  | plain e => exact h e (by simp [guards])
  | priv a d =>
    have z := (predicted a d (solve a (.con true)) x y).mp b
    rw [value,z]
    exact restore x a (.con true) h

theorem localExact (s : Piece ι) (x : ι → Bool) (h : value x x s = true)
    (u : rigid x s) : ok x (guards s) ∧ follows x x (writes s) := by
  cases s with
  | plain e => exact ⟨by simpa only [value,guards,ok,List.forall_mem_singleton] using h,by simp [follows,writes]⟩
  | priv a d =>
    exact ⟨complete x a (.con true) _ u h,
      (predicted a d _ x x).mpr (recover x a (.con true) _ u h).symm⟩

theorem localBill (s : Piece ι) (w : ι → Nat) :
    (writes s).map Prod.fst = inside s ∧
    ((guards s).map (weight w)).sum + ((writes s).map fun z => weight w z.2).sum =
      outside w s := by
  cases s with
  | plain e => simp [guards,writes,inside,outside]
  | priv a d =>
    refine ⟨keys a d _,?_⟩
    simp only [guards,writes,price,conserve,weight,Nat.add_zero,outside]

def reduced (p : ι → Bool) (es : List (Expr ι)) :=
  es.flatMap fun e => guards (separate p e)

def predictions (p : ι → Bool) (es : List (Expr ι)) :=
  es.flatMap fun e => writes (separate p e)

def bill (w : ι → Nat) (es : List (Expr ι)) := (es.map (weight w)).sum

theorem accounting (p : ι → Bool) (es : List (Expr ι)) (w : ι → Nat) :
    (((predictions p es).map Prod.fst).map w).sum =
      bill (fun i => if p i then w i else 0) es ∧
    bill w (reduced p es) + ((predictions p es).map fun z => weight w z.2).sum =
      bill (fun i => if p i then 0 else w i) es := by
  unfold bill predictions reduced
  induction es with
  | nil => simp
  | cons e es ih =>
    have a := localBill (separate p e) w
    have b := partition p w e
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,a.1,b.1,ih.1]
    exact ⟨trivial, by omega⟩

theorem sound (p x y : ι → Bool) (es : List (Expr ι)) (h : ok x (reduced p es))
    (b : follows x y (predictions p es)) : ok (mix p x y) es := by
  intro e he
  rw [← semantics]
  exact localSound _ x y (fun t ht => h t (List.mem_flatMap.mpr ⟨e,he,ht⟩))
    (fun z hz => b z (List.mem_flatMap.mpr ⟨e,he,hz⟩))

theorem exactOn (p x : ι → Bool) (es : List (Expr ι)) (h : ok x es)
    (u : ∀ e ∈ es, rigid x (separate p e)) :
    ok x (reduced p es) ∧ follows x x (predictions p es) := by
  have a (e) (he : e ∈ es) := localExact (separate p e) x (by
    rw [semantics,show mix p x x = x by funext i; simp [mix]]
    exact h e he) (u e he)
  constructor
  · intro t ht
    obtain ⟨e,he,h'⟩ := List.mem_flatMap.mp ht
    exact (a e he).1 t h'
  · intro z hz
    obtain ⟨e,he,h'⟩ := List.mem_flatMap.mp hz
    exact (a e he).2 z h'

theorem install {β : Type} (f : β → Bool) (bs : List (ι × β))
    (h : (bs.map Prod.fst).Nodup) :
    ∃ y : ι → Bool, ∀ z ∈ bs, y z.1 = f z.2 := by
  classical
  induction bs with
  | nil => exact ⟨fun _ => false,by simp⟩
  | cons z bs ih =>
    rw [List.map_cons,List.nodup_cons] at h
    obtain ⟨y,hy⟩ := ih h.2
    refine ⟨fun i => if i = z.1 then f z.2 else y i,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · simp
    · have ne : v.1 ≠ z.1 := fun eq => h.1 (List.mem_map.mpr ⟨v,hv,eq⟩)
      simp [ne,hy v hv]

theorem liftChecks (p x : ι → Bool) (cs : List (Check ι))
    (h : ok x (reduced p (cs.map equation)))
    (n : ((predictions p (cs.map equation)).map Prod.fst).Nodup) :
    ∃ z, Meets z cs ∧ ∀ i, p i = false → z i = x i := by
  obtain ⟨y,hy⟩ := install (ev x) _ n
  exact ⟨mix p x y,(equations cs _).mp (sound p x y _ h hy),fun i hi => by simp [mix,hi]⟩

end Sparse.Cut
#print axioms Sparse.Cut.equations
#print axioms Sparse.Cut.localSound
#print axioms Sparse.Cut.localExact
#print axioms Sparse.Cut.localBill
#print axioms Sparse.Cut.accounting
#print axioms Sparse.Cut.sound
#print axioms Sparse.Cut.exactOn
#print axioms Sparse.Cut.install
#print axioms Sparse.Cut.liftChecks
