import BlockEvent

namespace Sparse.Select
open Sparse.Stage Sparse.Elim Sparse.Pack Sparse.Cut Sparse.Affine Sparse.Cascade
open scoped Classical
variable {n w K H B R rounds passes m limit : Nat} {α : Type}
    {q : Law α} {raw : α → Vec n} {y : α → Fin w → Bool}
    {t : Chain (Source n w)} {val : α → Wire t → Bool}
    (z : Layout.Frame t q H B R K raw y val m rounds limit passes)
variable (a : Allocation z) (d : Fin n)
variable (f : Filling z a d)
open Sparse.Name
variable {D : Nat}

theorem events (wide : 2*H+2 ≤ D) (bs : List (List (Write (Label t)))) (sub : bs ⊆ a.bad) :
    ∃ cs : List (Name.Charge n D 1), cs.length = bs.length ∧
      (∀ c ∈ cs, halfCost c) ∧
      (∀ x, Name.total cs (Layout.vector z.a raw y val x) ≤
        Stage.sum bs.flatten (mismatch z d f.mask x)) ∧
      ∀ i, Stage.sum cs (fun c => bit (Name.affected c i)) ≤
        Stage.sum bs.flatten (markSite d f.sites i) := by
  induction bs with
  | nil => exact ⟨[],rfl,by simp,fun _ => .refl,fun _ => .refl⟩
  | cons b bs ih =>
    obtain ⟨c,h,g,k⟩ := event z a d f wide b (sub List.mem_cons_self)
    obtain ⟨cs,l,u,v,w⟩ := ih (fun _ e => sub (List.mem_cons_of_mem _ e))
    refine ⟨c::cs,by simp [l],List.forall_mem_cons.mpr ⟨h,u⟩,?_,?_⟩
    · intro x
      rw [List.flatten_cons,Stage.sum,List.map_append,List.sum_append]
      exact Nat.add_le_add (g x) (v x)
    intro i
    simp only [List.flatten_cons,Stage.sum,List.map_cons,List.sum_cons,List.map_append,List.sum_append]
    exact Nat.add_le_add (k i) (w i)

include f in
theorem rare {p : Law (Vec n)} {e : Nat} (fair : Fair p)
    (wide : 2*H+2 ≤ D) (law : Close p q raw (D*(H+1)^rounds) e) (small : 4*e ≤ mass p) :
    a.bad.length*mass p ≤ 4*(R+B*Name.allowance n B R e rounds) := by
  obtain ⟨cs,l,h,g,k⟩ := events z a d f wide a.bad (fun _ b => b)
  have law' : Close p q raw (D*(H+1)^z.j) e :=
    fun s b => law s (Nat.le_trans b (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt z.early))))
  have inc : ∀ i ∈ z.seen, (cs.filter fun c => Name.affected c i).length ≤ B := by
    intro i hi
    rw [filterSum]
    apply Nat.le_trans (k i)
    exact Nat.le_trans (Sparse.Split.costSub _ _ _ (List.sublist_append_right a.sel _))
      (f.bound i hi)
  have b := discarded z.ready.growth fair (by omega : H+1 ≤ D) law' small cs h inc
  rw [l] at b
  apply Nat.le_trans b
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ (allowanceMono (Nat.le_of_lt z.early)))
  apply Nat.le_trans _ f.errors
  apply q.mono
  intro x
  exact Nat.le_trans (g x) (Sparse.Split.costSub _ _ _ (List.sublist_append_right a.sel _))

include f in
theorem coveredAll {p : Law (Vec n)} {e err : Nat} (fair : Fair p) (pos : 0 < mass p)
    (wide : 2*H+2 ≤ D) (law : Close p q raw (D*(H+1)^rounds) e) (small : 4*e ≤ mass p)
    (budget : (2*cuts t+9*m)*mass p + 8*(R+B*Name.allowance n B R e rounds) ≤ err*mass p) :
    Coverage z err := by
  apply coverOf z a _ ⟨promote z a d f,goodBatch z a d f,by simp [promote]⟩
  have b := rare z a d f fair wide law small
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.add_mul, Nat.mul_assoc 2 a.bad.length]
  omega

end Sparse.Select
#print axioms Sparse.Select.events
#print axioms Sparse.Select.rare
#print axioms Sparse.Select.coveredAll
