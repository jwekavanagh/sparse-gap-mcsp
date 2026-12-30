import Pins

namespace Sparse.Cut
open Sparse.Elim Sparse.Pack
variable {ι : Type}

/-- The catalog retains the original assignments. Only coordinates still
allowed to vary must match a representative. -/
structure Fiber (x : ι → Bool) (free : ι → Prop) (es : List (Expr ι))
    (l : List (ι → Bool)) : Prop where
  sat : ok x es
  cover : ∀ v, ok v es → (∀ i, ¬free i → v i = x i) →
    ∃ z ∈ l, ∀ i, free i → v i = z i

def nextFree (free : ι → Prop) (p x : ι → Bool) (es : List (Expr ι)) (i : ι) :=
  free i ∧ p i = false ∧ i ∉ pins p x es

theorem step {x : ι → Bool} {free : ι → Prop} {es : List (Expr ι)}
    {l : List (ι → Bool)} (f : Fiber x free es l) (p : ι → Bool)
    (select : ∀ i, p i = true → free i)
    (n : ((predictions p es).map Prod.fst).Nodup) :
    Fiber x (nextFree free p x es) (reduced p (retain p x es)) l := by
  refine ⟨(sample _ _ _ f.sat).1,?_⟩
  intro v h fix
  have pin : ∀ i ∈ pins p x es, v i = x i :=
    fun i hi => fix i (fun k => k.2.2 hi)
  obtain ⟨y,hy,_⟩ := replay _ _ _ _ f.sat n pin h
  have same : ∀ i, ¬free i → mix p v y i = x i := by
    intro i hi
    have a : p i ≠ true := fun e => hi (select i e)
    simp [mix,a,fix i (fun k => hi k.1)]
  obtain ⟨z,hz,e⟩ := f.cover _ hy same
  refine ⟨z,hz,?_⟩
  intro i hi
  simpa [mix,hi.2.1] using e i hi.1

theorem losses {x : ι → Bool} {free : ι → Prop} {es : List (Expr ι)}
    {l : List (ι → Bool)} (f : Fiber x free es l) (p : ι → Bool)
    (select : ∀ i, p i = true → free i)
    (n : ((predictions p es).map Prod.fst).Nodup)
    (M d : Nat) (small : l.length ≤ 2^M)
    (width : ∀ e ∈ es, (leaves e).length ≤ d) :
    (protect p x es).length ≤ M ∧ (pins p x es).length ≤ M*d := by
  have a : (protect p x es).length ≤ M := by
    rw [protectedCount]
    let catalog := l.map (mix p x)
    have b : catalog.length ≤ 2^M := by simpa [catalog] using small
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    refine Nat.le_trans (project p x es catalog n f.sat ?_) b
    intro y hy
    obtain ⟨z,hz,e⟩ := f.cover _ hy (by
      intro i hi
      have a : p i ≠ true := fun eq => hi (select i eq)
      simp [mix,a])
    refine List.mem_map.mpr ⟨z,hz,?_⟩
    funext i
    cases k : p i with
    | false => simp [mix,k]
    | true => simpa [mix,k] using (e i (select i k)).symm
  exact ⟨a,Nat.le_trans (pinCost p x es d width) (Nat.mul_le_mul_right d a)⟩

variable {m w : Nat}
def variableSite (t : Chain (Source m w)) : Label t → Prop
  | .inl (.inr _) => False
  | _ => True

def catalogFor (t : Chain (Source m w)) (z : Fin w → Bool) (l : List (Fin m → Bool)) :=
  l.map fun x => env t x z (trace t (feed x z))

theorem start (t : Chain (Source m w)) (x : Fin m → Bool) (z : Fin w → Bool)
    (a : Wire t → Bool) (h : Solves t (feed x z) a)
    (l : List (Fin m → Bool)) (catalog : ∀ y, Accept (eval t) y → y ∈ l) :
    Fiber (env t x z a) (variableSite t) (forest t) (catalogFor t z l) := by
  refine ⟨(equations _ _).mpr h,?_⟩
  intro v hv fix
  let y := fun i => v (.inl (.inl i))
  let b := fun j => v (.inr j)
  have e : v = env t y z b := by
    funext i
    match i with
    | .inl (.inl _) | .inr _ => rfl
    | .inl (.inr (.inl j)) => exact fix (.inl (.inr (.inl j))) (fun h => h)
    | .inl (.inr (.inr j)) => exact fix (.inl (.inr (.inr j))) (fun h => h)
  rw [e] at hv
  have g := (graph t (feed y z) b).mp ((equations _ _).mp hv)
  have mem : v ∈ catalogFor t z l :=
    List.mem_map.mpr ⟨y,catalog y ⟨z,g.1⟩,(e.trans (congrArg (env t y z) g.2)).symm⟩
  exact ⟨v,mem,fun _ _ => rfl⟩

end Sparse.Cut
#print axioms Sparse.Cut.step
#print axioms Sparse.Cut.losses
#print axioms Sparse.Cut.start
