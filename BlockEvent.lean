import Promote
import Conflicts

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

theorem joinedSite (i j l : Fin n) (s u : List (Fin n)) :
    bit (decide (i ∈ j::l::(s++u))) ≤
    bit (decide (i ∈ j::s)) + bit (decide (i ∈ l::u)) := by
  by_cases h : i ∈ j::l::(s++u)
  · have q : i ∈ j::s ∨ i ∈ l::u := by simp at h ⊢; simp_all [or_assoc,or_left_comm]
    rcases q with e|e <;> simp [bit,h,e] <;> omega
  simp [bit,h]

theorem blockSub (b : List (Write (Label t))) (hb : b ∈ a.bad) :
    b.Sublist (pending z a) := by
  obtain ⟨u,v,e⟩ := List.append_of_mem hb
  unfold pending
  rw [e,List.flatten_append,List.flatten_cons]
  exact (List.sublist_append_left _ _).trans ((List.sublist_append_right _ _).trans
    (List.sublist_append_right _ _))

theorem event (wide : 2*H+2 ≤ D) (b : List (Write (Label t))) (hb : b ∈ a.bad) :
    ∃ c : Name.Charge n D 1, halfCost c ∧
      (∀ x, c.cost (Layout.vector z.a raw y val x) ≤ Stage.sum b (mismatch z d f.mask x)) ∧
      ∀ i, bit (Name.affected c i) ≤ Stage.sum b (markSite d f.sites i) := by
  have sub := blockSub z a b hb
  rcases a.conflicts b hb with ⟨v,rfl,h⟩|⟨v,w,j,rfl,h,g⟩
  · have u := sub.subset List.mem_cons_self
    have loc : Local (f.sites v) (fun x => f.mask v x false) :=
      fun x y e => congrFun (f.loc v u x y e) false
    have s := f.width v u
    have k : (f.sites v).length + 1 ≤ D := by omega
    refine ⟨_,halfCertain (dst d v) _ _ loc k (f.fresh _ u _ u),?_,?_⟩
    · intro x
      simp [certain,Stage.sum,mismatch,f.fixed v u h]
    intro i
    simp [Name.affected,certain,Stage.sum,markSite]
  have u := sub.subset List.mem_cons_self
  have l := sub.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have nd := (destinations z a d).sublist (sub.map (dst d))
  have ne : dst d v ≠ dst d w := by simpa using nd
  let sites := f.sites v ++ f.sites w
  have p : Local sites (f.mask v) :=
    fun x y e => f.loc _ u x y (fun i hi => e i (List.mem_append.mpr (.inl hi)))
  have r : Local sites (f.mask w) :=
    fun x y e => f.loc _ l x y (fun i hi => e i (List.mem_append.mpr (.inr hi)))
  have k : sites.length + 2 ≤ D := by
    have := f.width v u
    have := f.width w l
    unfold sites; rw [List.length_append]
    omega
  have out : ∀ i ∈ pending z a, dst d i ∉ sites := by
    intro i hi
    simp [sites,f.fresh v u i hi,f.fresh w l i hi]
  refine ⟨_,halfCouple _ _ _ _ _ p r k ne (out _ u) (out _ l),?_,?_⟩
  · intro x
    simp only [couple,paired,Stage.sum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,mismatch,arg,h,g,List.headD_cons]
    exact (pairBits _ _ _ _ _).1
  intro i
  simp only [Name.affected,couple,Stage.sum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.add_zero,markSite]
  exact joinedSite _ _ _ _ _

end Sparse.Select
#print axioms Sparse.Select.joinedSite
#print axioms Sparse.Select.blockSub
#print axioms Sparse.Select.event
