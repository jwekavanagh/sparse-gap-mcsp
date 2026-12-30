import Omit
import Gap

namespace Sparse.Inner
open Sparse.Affine
variable {m n b : Nat} {α β : Type}

def localFair (p : Law (Vec m)) (s : List (Fin m)) :=
  ∀ i ∈ s, ∀ f, p.M (fun x => f (toggle x i)) = p.M f

theorem partialAvg (p : Law (Vec m)) (s : List (Fin m)) (h : localFair p s)
    (f : Vec m → Nat) :
    p.M (fun x => vary s x f) = p.M f * 2^s.length := by
  induction s with
  | nil => simp [vary]
  | cons i s ih =>
    have e : (fun x => vary (i::s) x f) =
        fun x => vary s x f + vary s (toggle x i) f :=
      funext fun x => Name.twoWays x i (fun y => vary s y f)
    rw [e,p.add,h i (by simp) (fun x => vary s x f),
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj)),List.length_cons,Nat.pow_succ,
      ← Nat.mul_assoc]
    omega

theorem varySame (s : List (Fin m)) (f : Vec m → Nat) (x y : Vec m)
    (h : ∀ u v, (∀ i, i ∉ s → u i = x i ∧ v i = y i) →
      (∀ i ∈ s, u i = v i) → f u = f v) :
    vary s x f = vary s y f := by
  induction s generalizing x y with
  | nil =>
    exact h x y (fun _ _ => ⟨rfl,rfl⟩) (by simp)
  | cons i s ih =>
    have eq (d : Bool) : vary s (Name.set i x d) f = vary s (Name.set i y d) f := by
      apply ih
      intro u v fix e
      apply h
      · intro j hj
        simp at hj
        simpa [Name.set,hj.1] using fix j hj.2
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|k
        · by_cases a : j ∈ s
          · exact e j a
          · have t := fix j a; simp [Name.set] at t; exact t.1.trans t.2.symm
        · exact e j k
    have e := congr (congrArg Nat.add (eq false)) (eq true)
    exact e

theorem sameMarginal (p r : Law (Vec m)) (s : List (Fin m))
    (hp : localFair p s) (hr : localFair r s) (f : Vec m → Nat) (h : Local s f) :
    mass r * p.M f = mass p * r.M f := by
  let z := vary s (fun _ => false) f
  have e : (fun x => vary s x f) = fun _ => z := by
    funext x
    exact varySame s f x _ (fun u v _ hv => h u v hv)
  have a := partialAvg p s hp f
  have c := partialAvg r s hr f
  rw [e,constM] at a c
  apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2) (n:=s.length))
  rw [Nat.mul_assoc,Nat.mul_assoc,← a,← c,Nat.mul_left_comm]

open scoped Classical

noncomputable def lookups (b : Nat) := random (codes b)
noncomputable def sample (a : Index m n) (q : Nat) (w : Seed n b) (t : Table b) :=
  encode a (fun x => t (key q w x))

def UniqueOn (s : List α) (g : α → β) := ∀ i ∈ s, ∀ j ∈ s, g i = g j → i = j

theorem restricted (a : Index m n) (q : Nat) (w : Seed n b) (s : List (Fin m))
    (injective : UniqueOn s (fun i => key q w (a.addr i))) (f : Vec m → Nat)
    (loc : Local s f) :
    mass (Name.uniform m) * (lookups b).M (fun t => f (sample a q w t)) =
      mass (lookups b) * (Name.uniform m).M f := by
  let lift := fun (v : Table b) (i : Fin m) =>
    if i ∈ s then sample a q w v i else false
  have fair : localFair (image (lookups b) lift) s := by
    intro i hi g
    have k (t : Table b) : lift (flip (key q w (a.addr i)) t) = toggle (lift t) i := by
      funext j
      by_cases e : j = i
      · subst j; simp [toggle,lift,hi,sample,encode,flip]
      by_cases h : j ∈ s
      · have ne : key q w (a.addr j) ≠ key q w (a.addr i) := fun eq => e (injective j h i hi eq)
        simp [toggle,lift,h,e,sample,encode,flip,ne]
      · simp [toggle,lift,h,e]
    have u := fairAt (codes b) _ (includesCode (key q w (a.addr i))) (fun v => g (lift v))
    simp only [k] at u
    exact u
  have eq : (fun t => f (sample a q w t)) = fun t => f (lift t) :=
    funext fun t => loc _ _ (fun i hi => by simp [lift,hi])
  rw [eq]
  exact sameMarginal _ _ s fair (fun i _ => Name.fairUniform m i) f loc

end Sparse.Inner
#print axioms Sparse.Inner.partialAvg
#print axioms Sparse.Inner.varySame
#print axioms Sparse.Inner.sameMarginal
#print axioms Sparse.Inner.restricted
