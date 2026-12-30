import Consumers
import Endpoint

namespace Sparse.Stage
open Sparse.Cut Sparse.Elim
variable {ι η : Type} {n E : Nat} {can : ι → Prop}

theorem certificatePerm {x : ι → Bool} {prior : List ι}
    {es ts : List (Expr ι)} {l : List (ι → Bool)}
    (h : Certified x can prior es l E) (perm : es.Perm ts) :
    Certified x can prior ts l E := by
  obtain ⟨s,sub,sz,f⟩ := h
  let check := fun t => ev x t
  have okCount := satCount _ _ _ sub f.sat
  have fail := (perm.filter (fun t => !(check t))).length_eq
  have p := Sparse.partition ts check
  have eq := perm.length_eq
  change (es.filter (fun t => !(check t))).length + s.length ≤ es.length at okCount
  refine ⟨ts.filter check,List.filter_sublist,by omega,?_,?_⟩
  · intro t ht
    exact (List.mem_filter.mp ht).2
  intro v g fix
  apply f.cover _ _ fix
  intro t ht
  exact g t (List.mem_filter.mpr ⟨perm.mem_iff.mp (sub.subset ht),f.sat _ ht⟩)

def isHidden (u : View ι η n can) (i : ι) := (u.label i).isRight

def lone (u : View ι η n can) (g : Guard ι) :=
  g.target.any (isHidden u) && decide (weight (Stage.hidden u) g.item = 1)

theorem alone (u : View ι η n can) (r : Guard ι) (i : ι) (j : η)
    (h : r.target = some i) (e : u.label i = .inr j) (a : Expr ι) (k : Peel i r.item a) :
    lone u r = decide (Split.holes (Pack.sub (fun j => Expr.lit (u.label j)) a) = 0) := by
  have w : Stage.hidden u i = 1 := by simp [Stage.hidden,e]
  unfold lone Split.holes
  rw [peelCost k,w,Pack.subWeight]
  simp [h,isHidden,e,weight]
  rfl

theorem classify (u : View ι η n can) (rs : List (Guard ι))
    (valid : ∀ r ∈ rs, Valid id r) :
    ∃ es ts ss, (rs.map Mark.item).Perm (es++ts) ∧ Tags u ts ss ∧
      ss.length = ((targets rs).filter (isHidden u)).length ∧
      Split.T (relabel u ss) = (rs.filter (lone u)).length := by
  induction rs with
  | nil => exact ⟨[],[],[],List.Perm.nil,Tags.nil,rfl,rfl⟩
  | cons r rs ih =>
    rw [List.forall_mem_cons] at valid
    obtain ⟨es,ts,ss,a,b,c,d⟩ := ih valid.2
    rw [List.map_cons]
    cases h : r.target with
    | none =>
      exact ⟨r.item::es,ts,ss,a.cons _,b,by simp [targets,h];exact c,by simp [lone,h] at d ⊢;exact d⟩
    | some i =>
      cases e : u.label i with
      | inl j =>
        exact ⟨r.item::es,ts,ss,a.cons _,b,by simpa [targets,isHidden,h,e] using c,by simpa [lone,isHidden,h,e] using d⟩
      | inr j =>
        obtain ⟨s,k⟩ := valid.1 i h
        refine ⟨es,r.item::ts,s::ss,?_,Tags.cons ⟨i,j,e,k⟩ b,?_,?_⟩
        · exact (a.cons _).trans List.perm_middle.symm
        · simpa [targets,isHidden,h,e] using c
        simp only [Split.T,relabel,List.map_cons,List.filter_cons,alone u r i j h e s k] at d ⊢
        split <;> simp [d]

end Sparse.Stage
#print axioms Sparse.Stage.certificatePerm
#print axioms Sparse.Stage.alone
#print axioms Sparse.Stage.classify
