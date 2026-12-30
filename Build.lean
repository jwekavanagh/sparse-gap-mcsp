import Bank

namespace Sparse.Inner
variable {n : Nat}

abbrev Store (n : Nat) := Table n → Prop

def plus (s : Store n) (f : Table n) : Store n := fun t => t = f ∨ s t

inductive Build : Store n → Nat → Store n → Prop
  | done {s t k} (sub : ∀ f, t f → s f) : Build s k t
  | gate {s a b} (ha : s a) (hb : s b) (p : Bool → Bool → Bool) :
      Build s 1 (plus s (fun x => p (a x) (b x)))
  | thenDo {s t u k j l} (a : Build s k t) (b : Build t j u) (budget : k+j ≤ l) :
      Build s l u

def Present {α : Type} (s : Store n) (v : Word n → α → Bool) :=
  ∀ f, s f → ∃ i, ∀ x, v x i = f x

theorem compile {s t : Store n} {k : Nat} (b : Build s k t)
    {α : Type} (v : Word n → α → Bool) (a : Present s v)
    (goal : Table n) (j : Nat)
    (rest : ∀ {β : Type} (w : Word n → β → Bool), Present t w →
      ∃ g ≤ j, ∃ f, Unsigned β g f ∧ ∀ x, goal x = f (w x)) :
    ∃ g ≤ k+j, ∃ f, Unsigned α g f ∧ ∀ x, goal x = f (v x) := by
  induction b generalizing α j with
  | done sub =>
    obtain ⟨g,h,f,c,e⟩ := rest v (fun p hp => a p (sub p hp))
    exact ⟨g,by omega,f,c,e⟩
  | @gate src u v0 ha hb p =>
    obtain ⟨i,hi⟩ := a _ ha
    obtain ⟨l,hl⟩ := a _ hb
    let w := fun x => extend (v x) (p (v x i) (v x l))
    have u : Present (plus src (fun x => p (u x) (v0 x))) w := by
      intro f hf
      rcases hf with rfl | m
      · exact ⟨none,fun x => by simp [w,extend,hi,hl]⟩
      · obtain ⟨r,e⟩ := a f m
        exact ⟨some r,e⟩
    obtain ⟨g,h,f,c,e⟩ := rest w u
    exact ⟨g+1,by omega,_,.gate i l p c,e⟩
  | thenDo x y bound ih jh =>
    obtain ⟨g,h,f,c,e⟩ := ih v a _ (fun w hw => jh w hw j rest)
    exact ⟨g,by omega,f,c,e⟩

def initial (n : Nat) : Store n := fun f =>
  (∃ i, f = fun x => x i) ∨ (∃ b, f = fun _ => b)

theorem finish {s : Store n} {k : Nat} (b : Build (initial n) k s)
    {f : Table n} (h : s f) : Small k f := by
  have p : Present (initial n) (fun x => Sum.elim x (id : Bool → Bool)) := by
    rintro t (⟨i,rfl⟩|⟨d,rfl⟩)
    · exact ⟨.inl i,fun _ => rfl⟩
    · exact ⟨.inr d,fun _ => rfl⟩
  apply compile b _ p f 0
  intro β w hw
  obtain ⟨i,hi⟩ := hw f h
  exact ⟨0,Nat.le_refl _,_,.out i,fun x => (hi x).symm⟩

theorem chooseGate (s : Store n) (i a b : Table n) (hi : s i) (ha : s a) (hb : s b) :
    Build s 3 (plus s (fun x => if i x then a x else b x)) := by
  have u := Build.gate hi ha Bool.and
  have v := Build.gate (s:=plus s (fun x => i x && a x))
    (a:=i) (b:=b) (.inr hi) (.inr hb) (fun l r => !l && r)
  let t := plus (plus s (fun x => i x && a x)) (fun x => !i x && b x)
  have w := Build.gate (s:=t) (a:=fun x => i x && a x) (b:=fun x => !i x && b x)
    (.inr (.inl rfl)) (.inl rfl) Bool.or
  apply Build.thenDo (Build.thenDo (Build.thenDo u v (l:=2) (by decide)) w (l:=3) (by decide))
    (j:=0) _ (by decide)
  apply Build.done
  intro f hf
  rcases hf with rfl|h
  · left; funext x; cases i x <;> simp
  · exact .inr (.inr (.inr h))

def Includes (t s : Store n) := ∀ f, s f → t f

theorem many {α : Type} (s : Store n) (l : List α) (f : α → Table n) (cost : α → Nat)
    (each : ∀ i ∈ l, ∀ t : Store n, Includes t s → Build t (cost i) (plus t (f i))) :
    ∃ u, Build s (l.map cost).sum u ∧ Includes u s ∧ ∀ i ∈ l, u (f i) := by
  induction l with
  | nil => exact ⟨s,.done (fun _ h => h),fun _ h => h,by simp⟩
  | cons i l ih =>
    rw [List.forall_mem_cons] at each
    obtain ⟨t,b,h,k⟩ := ih each.2
    refine ⟨_,.thenDo b (each.1 t h) (by simp [Nat.add_comm]),fun _ m => .inr (h _ m),?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|m
    · exact .inl rfl
    · exact .inr (k _ m)

def parity {α : Type} (f : α → Table n) : List α → Table n
  | [], _ => false
  | i::l, x => f i x ^^ parity f l x

theorem parityBuild {α : Type} (s : Store n) (l : List α) (f : α → Table n)
    (zero : s (fun _ => false)) (h : ∀ i ∈ l, s (f i)) :
    Build s l.length (plus s (parity f l)) := by
  induction l with
  | nil =>
    apply Build.done
    rintro t (rfl|ht)
    · exact zero
    · exact ht
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    have g := Build.gate (s:=plus s (parity f l)) (a:=f i) (b:=parity f l)
      (.inr h.1) (.inl rfl) Bool.xor
    apply Build.thenDo (Build.thenDo (ih h.2) g (l:=l.length+1) (Nat.le_refl _))
      (j:=0) _ (by simp)
    apply Build.done
    rintro t (rfl|ht)
    · exact .inl rfl
    · exact .inr (.inr ht)

variable {b : Nat}
def partialLookup (hash : Word n → Word b) (tab : Table b) (l : List (Fin b))
    (v : Word b) : Table n := fun x => tab (fun j => if j ∈ l then hash x j else v j)

theorem lookupBuild (hash : Word n → Word b) (tab : Table b) (l : List (Fin b))
    (v : Word b) (s : Store n) (con : ∀ d, s (fun _ => d))
    (h : ∀ i, s (fun x => hash x i)) :
    Build s (3*(2^l.length-1)) (plus s (partialLookup hash tab l v)) := by
  induction l generalizing v s with
  | nil =>
    apply Build.done
    rintro t (rfl|ht)
    · unfold partialLookup; simpa using (con (tab v))
    · exact ht
  | cons i l ih =>
    let arg := fun (d : Bool) (j : Fin b) => if j = i then d else v j
    let f := fun d => partialLookup hash tab l (arg d)
    have eq : partialLookup hash tab (i::l) v =
        fun x => if hash x i then f true x else f false x := by
      funext x
      cases e : hash x i <;> simp only [f,partialLookup,↓reduceIte,Bool.false_eq_true] <;>
        apply congrArg tab <;> funext j <;> by_cases a : j = i
      all_goals simp [a,arg,e]
    rw [eq]
    have u := ih (arg true) s con h
    have w := ih (arg false) (plus s (f true)) (fun d => .inr (con d)) (fun j => .inr (h j))
    have g := chooseGate (plus (plus s (f true)) (f false))
      (fun x => hash x i) (f true) (f false) (.inr (.inr (h i))) (.inr (.inl rfl)) (.inl rfl)
    let k := 3*(2^l.length-1)
    apply Build.thenDo (Build.thenDo (Build.thenDo u w (l:=k+k) (Nat.le_refl _)) g
      (l:=k+k+3) (Nat.le_refl _)) (j:=0)
    · apply Build.done
      rintro t (rfl|ht)
      · exact .inl rfl
      · exact .inr (.inr (.inr ht))
    · have pos : 0 < 2^l.length := Nat.pow_pos (by decide)
      rw [List.length_cons,Nat.pow_succ]
      unfold k
      omega

end Sparse.Inner
#print axioms Sparse.Inner.compile
#print axioms Sparse.Inner.finish
#print axioms Sparse.Inner.chooseGate
#print axioms Sparse.Inner.many
#print axioms Sparse.Inner.parityBuild
#print axioms Sparse.Inner.lookupBuild
