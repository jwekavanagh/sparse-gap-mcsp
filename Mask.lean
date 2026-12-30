import Elim
import Support

namespace Sparse.Pack
open Sparse.Elim
variable {α β : Type}

/-- Cost counts binary nodes only. Negations decorate edges. -/
def area : Expr α → Nat
  | .lit _ | .con _ => 0
  | .inv a => area a
  | .xor a b | .mul a b => area a + area b + 1

def sub (v : α → Expr β) : Expr α → Expr β
  | .lit i => v i
  | .con x => .con x
  | .inv a => .inv (sub v a)
  | .xor a b => .xor (sub v a) (sub v b)
  | .mul a b => .mul (sub v a) (sub v b)

theorem subEv (v : α → Expr β) (x : β → Bool) (a : Expr α) :
    ev x (sub v a) = ev (fun i => ev x (v i)) a := by
  induction a <;> simp_all only [ev,sub]

theorem subWeight (v : α → Expr β) (w : β → Nat) (a : Expr α) :
    weight w (sub v a) = weight (fun i => weight w (v i)) a := by
  induction a <;> simp_all only [weight,sub]

theorem subArea (v : α → Expr β) (a : Expr α) :
    area (sub v a) = area a + weight (fun i => area (v i)) a := by
  induction a <;> simp only [area,sub,weight] <;> omega

theorem weightAdd (u v : α → Nat) (a : Expr α) :
    weight (fun i => u i + v i) a = weight u a + weight v a := by
  induction a <;> simp only [weight] <;> omega

theorem weightMul (u : α → Nat) (k : Nat) (a : Expr α) :
    weight (fun i => u i * k) a = weight u a * k := by
  induction a <;> simp_all only [weight,Nat.add_mul,Nat.zero_mul]

theorem areaLeaves (a : Expr α) : weight (fun _ => 1) a ≤ area a + 1 := by
  induction a <;> simp only [weight,area] <;> omega

theorem areaBound (K : Nat) (v : α → Expr β) (h : ∀ i, area (v i) < K)
    (p : 0 < K) (a : Expr α) (small : area a ≤ 1) : area (sub v a) < 2*K := by
  have z (b : Expr α) (eq : area b = 0) : area (sub v b) < K := by
    induction b <;> simp only [sub,area] at * <;> first | apply h | omega | solve_by_elim
  induction a with
  | lit i => simp only [sub]; have := h i; omega
  | con b => simp only [area,sub]; omega
  | inv a ih => exact ih small
  | xor a b | mul a b =>
    simp only [area,sub] at *
    have := z a (by omega)
    have := z b (by omega)
    omega

def signed (p : Bool) (a : Expr α) := if p then Expr.inv a else a
theorem signedSpec (x : α → Bool) (p : Bool) (a : Expr α) :
    ev x (signed p a) = (ev x a ^^ p) ∧ area (signed p a) = area a := by
  cases p <;> simp [signed,ev,area]

theorem unary (i : α) (p : Bool → Bool) :
    ∃ a : Expr α, area a = 0 ∧ ∀ x, ev x a = p (x i) := by
  by_cases h : p false = p true
  · refine ⟨.con (p false),rfl,?_⟩
    intro x
    cases x i <;> simp [ev,h]
  · refine ⟨signed (p false) (.lit i),by cases p false <;> rfl,?_⟩
    intro x
    rw [(signedSpec x _ _).1,ev]
    cases x i <;> cases l : p false <;> cases r : p true <;> simp_all

/-- Every two-input truth table is constant, a signed projection, a
signed parity or a signed conjunction of signed inputs. -/
theorem masks (i j : α) (p : Bool → Bool → Bool) :
    ∃ a : Expr α, area a ≤ 1 ∧ ∀ x, ev x a = p (x i) (x j) := by
  have cases16 : ∀ a b c d : Bool,
      let f := fun u v : Bool => if u then (if v then d else c) else (if v then b else a)
      (∀ u v, f u v = f u false) ∨ (∀ u v, f u v = f false v) ∨
      (∃ s : Bool, ∀ u v, f u v = (u ^^ v ^^ s)) ∨
      (∃ s t w : Bool, ∀ u v, f u v = (((u ^^ s) && (v ^^ t)) ^^ w)) := by decide
  have eq : (fun u v : Bool => if u then (if v then p true true else p true false)
      else (if v then p false true else p false false)) = p := by
    funext u v; cases u <;> cases v <;> rfl
  have k := cases16 (p false false) (p false true) (p true false) (p true true)

  rw [eq] at k
  rcases k with h | h | ⟨s,h⟩ | ⟨s,t,w,h⟩
  · obtain ⟨a,b,e⟩ := unary i (fun u => p u false)
    exact ⟨a,by omega,fun x => (e x).trans (h _ _).symm⟩
  · obtain ⟨a,b,e⟩ := unary j (p false)
    exact ⟨a,by omega,fun x => (e x).trans (h _ _).symm⟩
  · refine ⟨signed s (.xor (.lit i) (.lit j)),by cases s <;> exact Nat.le_refl _,?_⟩
    intro x
    rw [(signedSpec x _ _).1,ev,ev,ev,h]
  · refine ⟨signed w (.mul (signed s (.lit i)) (signed t (.lit j))),?_,?_⟩
    · cases s <;> cases t <;> cases w <;> exact Nat.le_refl _
    intro x
    rw [(signedSpec x _ _).1,ev,(signedSpec x _ _).1,(signedSpec x _ _).1,ev,ev,h]

end Sparse.Pack
#print axioms Sparse.Pack.subEv
#print axioms Sparse.Pack.subWeight
#print axioms Sparse.Pack.subArea
#print axioms Sparse.Pack.weightAdd
#print axioms Sparse.Pack.weightMul
#print axioms Sparse.Pack.areaLeaves
#print axioms Sparse.Pack.areaBound
#print axioms Sparse.Pack.signedSpec
#print axioms Sparse.Pack.unary
#print axioms Sparse.Pack.masks
