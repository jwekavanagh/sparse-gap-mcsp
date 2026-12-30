import Init

namespace Sparse.Elim

/-- Expressions without private inputs. A label counts each occurrence,
even when the same external value supplies several leaves. -/
inductive Expr (ι : Type) where
  | lit (i : ι)
  | con (v : Bool)
  | inv (a : Expr ι)
  | xor (a b : Expr ι)
  | mul (a b : Expr ι)

variable {ι : Type}

def ev (x : ι → Bool) : Expr ι → Bool
  | .lit i => x i
  | .con v => v
  | .inv a => !ev x a
  | .xor a b => ev x a ^^ ev x b
  | .mul a b => ev x a && ev x b

def weight (w : ι → Nat) : Expr ι → Nat
  | .lit i => w i
  | .con _ => 0
  | .inv a => weight w a
  | .xor a b | .mul a b => weight w a + weight w b

/-- The subtree spanned by one or more private occurrences. At each
one-sided gate put the private side first. Each cut leaf is fresh. -/
inductive Active (ι : Type) where
  | single
  | inv (a : Active ι)
  | phase (a : Active ι) (side : Expr ι)
  | pass (a : Active ι) (side : Expr ι)
  | parity (a b : Active ι)
  | meet (a b : Active ι)

def ports (w : ι → Nat) : Active ι → Nat
  | .single => 0
  | .inv a => ports w a
  | .phase a s | .pass a s => ports w a + weight w s
  | .parity a b | .meet a b => ports w a + ports w b

def Data (β : Type) : Active ι → Type
  | .single => β
  | .inv a | .phase a _ | .pass a _ => Data β a
  | .parity a b | .meet a b => Data β a × Data β b

def read (x : ι → Bool) : (a : Active ι) → Data Bool a → Bool
  | .single, v => v
  | .inv a, v => !read x a v
  | .phase a s, v => read x a v ^^ ev x s
  | .pass a s, v => read x a v && ev x s
  | .parity a b, v => read x a v.1 ^^ read x b v.2
  | .meet a b, v => read x a v.1 && read x b v.2

theorem other (a : Active ι) (v : Data Bool a) : ∃ u : Data Bool a, u ≠ v := by
  induction a with
  | single =>
    change Bool at v
    exact ⟨!v,by cases v <;> intro h <;> contradiction⟩
  | inv a ih | phase a s ih | pass a s ih => exact ih v
  | parity a b ih _ | meet a b ih _ =>
    obtain ⟨u,h⟩ := ih v.1
    exact ⟨(u,v.2),fun e => h (congrArg Prod.fst e)⟩

def Unique (x : ι → Bool) (a : Active ι) (v : Data Bool a) : Prop :=
  ∀ u, read x a u = read x a v → u = v

theorem fork {A B : Type} (f : A → Bool) (g : B → Bool)
    (a : A) (b : B) (gate : Bool → Bool → Bool)
    (h : ∀ p : A × B, gate (f p.1) (g p.2) = gate (f a) (g b) → p = (a,b)) :
    (∀ u, f u = f a → u = a) ∧ (∀ v, g v = g b → v = b) := by
  constructor
  · intro u e
    exact congrArg Prod.fst (h (u,b) (by simp [e]))
  · intro v e
    exact congrArg Prod.snd (h (a,v) (by simp [e]))

theorem impossible {x : ι → Bool} {a b : Active ι}
    {v : Data Bool (.parity a b)} (h : Unique x (.parity a b) v) : False := by
  obtain ⟨u,nu⟩ := other a v.1
  obtain ⟨w,nw⟩ := other b v.2
  have k := fork (read x a) (read x b) v.1 v.2 Bool.xor h
  have e : read x a u ≠ read x a v.1 := fun eq => nu (k.1 _ eq)
  have d : read x b w ≠ read x b v.2 := fun eq => nw (k.2 _ eq)
  have z := (by decide : ∀ i j r s : Bool, i ≠ j → r ≠ s → (i ^^ r) = (j ^^ s))
    _ _ _ _ e d
  exact nu (congrArg Prod.fst (h (u,w) z))

theorem both {x : ι → Bool} {a b : Active ι}
    {v : Data Bool (.meet a b)} (h : Unique x (.meet a b) v) :
    read x a v.1 = true ∧ read x b v.2 = true := by
  constructor
  · cases z : read x a v.1 with
    | true => rfl
    | false =>
      obtain ⟨u,ne⟩ := other b v.2
      exact False.elim (ne (congrArg Prod.snd (h (v.1,u) (by simp [read,z]))))
  · cases z : read x b v.2 with
    | true => rfl
    | false =>
      obtain ⟨u,ne⟩ := other a v.1
      exact False.elim (ne (congrArg Prod.fst (h (u,v.2) (by simp [read,z]))))

/-- All tests assert truth. Even a structurally impossible parity
meeting gets a sound partial inverse, choosing a fixed left output. -/
def tests : Active ι → Expr ι → List (Expr ι)
  | .single, _ => []
  | .inv a, t => tests a (.inv t)
  | .phase a s, t => tests a (.xor t s)
  | .pass a s, t => s :: tests a t
  | .parity a b, t => tests a (.con false) ++ tests b t
  | .meet a b, t => t :: (tests a (.con true) ++ tests b (.con true))

def solve : (a : Active ι) → Expr ι → Data (Expr ι) a
  | .single, t => t
  | .inv a, t => solve a (.inv t)
  | .phase a s, t => solve a (.xor t s)
  | .pass a _, t => solve a t
  | .parity a b, t => (solve a (.con false),solve b t)
  | .meet a b, _ => (solve a (.con true),solve b (.con true))

def applySol (x : ι → Bool) : (a : Active ι) → Data (Expr ι) a → Data Bool a
  | .single, e => ev x e
  | .inv a, e | .pass a _, e | .phase a _, e => applySol x a e
  | .parity a b, e | .meet a b, e => (applySol x a e.1,applySol x b e.2)

def paid (w : ι → Nat) : (a : Active ι) → Data (Expr ι) a → Nat
  | .single, e => weight w e
  | .inv a, e | .pass a _, e | .phase a _, e => paid w a e
  | .parity a b, e | .meet a b, e => paid w a e.1 + paid w b e.2

def ok (x : ι → Bool) (ts : List (Expr ι)) := ∀ s ∈ ts, ev x s = true

theorem cons (x : ι → Bool) (s : Expr ι) (ts : List (Expr ι)) :
    ok x (s::ts) ↔ ev x s = true ∧ ok x ts := by simp [ok]

theorem app (x : ι → Bool) (ss ts : List (Expr ι)) :
    ok x (ss++ts) ↔ ok x ss ∧ ok x ts := by simp [ok]; grind

theorem conserve (w : ι → Nat) (a : Active ι) (t : Expr ι) :
    ((tests a t).map (weight w)).sum + paid w a (solve a t) = ports w a + weight w t := by
  induction a generalizing t with
  | single => simp [tests,ports,paid,solve]
  | inv a ih => exact ih (.inv t)
  | phase a s ih =>
    have := ih (.xor t s)
    simp only [weight] at this
    simp only [tests,ports,paid,solve]; omega
  | pass a s ih =>
    have := ih t
    simp only [tests,ports,paid,solve,List.map_cons,List.sum_cons]; omega
  | parity a b ih jh =>
    have p := ih (.con false)
    have q := jh t
    simp only [weight] at p
    simp only [tests,ports,paid,solve,List.map_append,List.sum_append]; omega
  | meet a b ih jh =>
    have p := ih (.con true)
    have q := jh (.con true)
    simp only [weight] at p q
    simp only [tests,ports,paid,solve,List.map_cons,List.sum_cons,List.map_append,List.sum_append]
    omega

theorem restore (x : ι → Bool) (a : Active ι) (t : Expr ι) (h : ok x (tests a t)) :
    read x a (applySol x a (solve a t)) = ev x t := by
  induction a generalizing t with
  | single => rfl
  | inv a ih =>
    simp only [read,applySol,solve,ih _ h,ev,Bool.not_not]
  | phase a s ih =>
    simp only [read,applySol,solve,ih _ h,ev]
    cases ev x t <;> cases ev x s <;> rfl
  | pass a s ih =>
    rw [tests,cons] at h
    simp [read,applySol,solve,ih _ h.2,h.1]
  | parity a b ih jh =>
    rw [tests,app] at h
    simp [read,applySol,solve,ih _ h.1,jh _ h.2,ev]
  | meet a b ih jh =>
    rw [tests,cons,app] at h
    simp [read,applySol,solve,ih _ h.2.1,jh _ h.2.2,ev,h.1]

theorem complete (x : ι → Bool) (a : Active ι) (t : Expr ι) (v : Data Bool a)
    (h : Unique x a v) (eq : read x a v = ev x t) : ok x (tests a t) := by
  induction a generalizing t with
  | single => simp [tests,ok]
  | inv a ih =>
    apply ih (.inv t) v
    · intro u e
      exact h u (by simp only [read,e])
    · rw [ev,← eq,read,Bool.not_not]
  | phase a s ih =>
    apply ih (.xor t s) v
    · intro u e
      exact h u (by simp only [read,e])
    · rw [ev,← eq,read]
      cases read x a v <;> cases ev x s <;> rfl
  | pass a s ih =>
    have side : ev x s = true := by
      cases z : ev x s with
      | true => rfl
      | false =>
        obtain ⟨u,ne⟩ := other a v
        exact False.elim (ne (h u (by simp [read,z])))
    rw [tests,cons]
    refine ⟨side,ih t v ?_ ?_⟩
    · intro u e
      exact h u (by simp only [read,e])
    · simpa [read,side] using eq
  | parity a b _ _ => exact False.elim (impossible h)
  | meet a b ih jh =>
    have z := both h
    have k := fork (read x a) (read x b) v.1 v.2 Bool.and h
    rw [tests,cons,app]
    exact ⟨by rw [← eq,read,z.1,z.2];rfl,ih _ _ k.1 z.1,jh _ _ k.2 z.2⟩

theorem recover (x : ι → Bool) (a : Active ι) (t : Expr ι) (v : Data Bool a)
    (h : Unique x a v) (eq : read x a v = ev x t) :
    applySol x a (solve a t) = v :=
  h _ ((restore x a t (complete x a t v h eq)).trans eq.symm)

end Sparse.Elim
#print axioms Sparse.Elim.other
#print axioms Sparse.Elim.fork
#print axioms Sparse.Elim.impossible
#print axioms Sparse.Elim.both
#print axioms Sparse.Elim.cons
#print axioms Sparse.Elim.app
#print axioms Sparse.Elim.conserve
#print axioms Sparse.Elim.restore
#print axioms Sparse.Elim.complete
#print axioms Sparse.Elim.recover
