import LocalMatch

namespace Sparse.Stage
open Sparse.Pack Sparse.Cut Sparse.Elim
variable {ι β : Type} {n w : Nat}

def mergeUniverse (a : Universe ι) (b : Universe β) : Universe (ι ⊕ β) where
  elems := a.elems.map Sum.inl ++ b.elems.map Sum.inr
  distinct := by
    rw [List.nodup_append]
    constructor
    · rw [List.Nodup,List.pairwise_map]
      exact List.Pairwise.imp (fun {_ _} h e => h (Sum.inl.inj e)) a.distinct
    constructor
    · rw [List.Nodup,List.pairwise_map]
      exact List.Pairwise.imp (fun {_ _} h e => h (Sum.inr.inj e)) b.distinct
    intro i hi j hj
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
    simp
  all := by rintro (i|j) <;> simp [a.all,b.all]

def numbers (n : Nat) : Universe (Fin n) :=
  ⟨List.finRange n,List.nodup_finRange n,List.mem_finRange⟩

def bits : Universe Bool :=
  ⟨[false,true],by decide,by intro i; cases i <;> simp⟩

def sources (n w : Nat) : Universe (Source n w) :=
  mergeUniverse (numbers n) (mergeUniverse (numbers w) bits)

def labels (t : Chain (Source n w)) : Universe (Label t) :=
  mergeUniverse (sources n w) ⟨roots t,Extract.rootsND t,Extract.allRoots t⟩

noncomputable def income (t : Chain (Source n w)) : Label t → Nat
  | .inl i => load t (atLabel (fun j => 1-onlyRaw j) i)
  | .inr i => degree t i - 1

theorem loadTotal (t : Chain ι) (s : List ι) (v : ι → ι → Nat) :
    sum s (fun i => load t (v i)) = load t (fun j => sum s (fun i => v i j)) := by
  unfold sum
  induction s with
  | nil => simp only [List.map_nil,List.sum_nil,zeroLoad]
  | cons i s ih => simp only [List.map_cons,List.sum_cons,loadAdd,ih]

theorem incomeTotal (t : Chain (Source n w)) :
    sum (labels t).elems (income t) + load t onlyRaw = surplus t + load t (fun _ => 1) := by
  have a := loadTotal t (sources n w).elems (atLabel (fun j => 1-onlyRaw j))
  simp only [diagonal] at a
  have b : load t (fun j => 1-onlyRaw j)+load t onlyRaw = load t (fun _ => 1) := by
    rw [← loadAdd]
    apply congrArg (load t)
    funext j
    cases j <;> rfl
  unfold labels
  rw [show ∀ (u : Universe (Source n w)) (v : Universe (Wire t)),
      sum (mergeUniverse u v).elems (income t) =
        sum u.elems (fun i => load t (atLabel (fun j => 1-onlyRaw j) i)) +
          sum v.elems (fun i => degree t i-1) by
    intro u v
    simp [sum,mergeUniverse,List.sum_append,Function.comp_def,income]]
  rw [a]
  change _ + ((roots t).map (fun i => degree t i-1)).sum + _ = _
  rw [(costSum t).1]
  omega

end Sparse.Stage
#print axioms Sparse.Stage.loadTotal
#print axioms Sparse.Stage.incomeTotal
