import Loose

namespace Sparse.Extract
open Sparse.Cut Sparse.Pack Sparse.Elim Sparse.Groups
variable {m w : Nat} {ι : Type}

theorem dotSum (s : List ι) (h : s.Nodup) (i : ι) (mem : i ∈ s)
    (f : ι → Nat) (g : ι → Nat) (eq : g i = f i) (zero : ∀ j, j ≠ i → g j = 0) :
    (s.map g).sum = f i := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem mem
  obtain ⟨_,u,d⟩ := List.nodup_append.mp h
  have z (t : List ι) (out : i ∉ t) : (t.map g).sum = 0 := by
    have e : t.map g = t.map (fun _ => 0) := List.map_congr_left (fun j hj =>
      zero j (by intro k; subst j; contradiction))
    rw [e,nilCost]
  have l : i ∉ a := fun hi => d i hi i (by simp) rfl
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,z a l,
    z b (List.nodup_cons.mp u).1,eq,Nat.zero_add,Nat.add_zero]

theorem rootCount (t : Tree m w) (i : Wire t) :
    bill (dot (Sum.inr i)) (forest t) = degree t i + 1 := by
  rw [Cut.total]
  have a : (fun j : Source m w => dot (Sum.inr (α:=Source m w) i) (Sum.inl j)) =
      fun _ => 0 := by funext j; simp [dot]
  rw [a,zeroLoad,Nat.zero_add]
  congr 1
  · apply dotSum _ (rootsND t) i (allRoots t i) (degree t)
    · simp [dot]
    · intro j hj; simp [dot,hj]
  · apply dotSum _ (rootsND t) i (allRoots t i) (fun _ => 1)
    · simp [dot]
    · intro j hj; simp [dot,hj]

theorem positive {K} (t : Chain ι) (p : Packed K t) (i : Wire t) :
    1 ≤ degree t i := by
  induction t with
  | out => nomatch i
  | letE a t ih =>
    change Option _ at i
    cases i with
    | none => exact p.2.1
    | some j => exact ih p.2.2.2 j

theorem rootFee {K} (t : Tree m w) (p : Packed K t) (d : Fin m) (i : Wire t) :
    fee (Groups.count use (.inr i) (rules t d)) ≤ degree t i - 1 +
      (if degree t i = 1 then 1 else 0) + (if loose t i then 1 else 0) := by
  have a := usesBound t d (.inr i)
  rw [par,rootCount] at a
  have b := positive t p i
  unfold fee loose
  simp only [decide_eq_true_eq]
  split <;> split <;> split <;> omega

theorem allFees {K} (t : Tree m w) (p : Packed K t) (d : Fin m) :
    charge use fee ((roots t).map Sum.inr) (rules t d) ≤
      surplus t + cuts t + ((roots t).filter (loose t)).length := by
  obtain ⟨a,b⟩ := costSum t
  rw [← a,← b]
  generalize roots t = l
  unfold charge
  induction l with
  | nil => simp
  | cons i l ih =>
    have h := rootFee t p d i
    cases k : loose t i <;>
      simp only [k,List.filter_cons,↓reduceIte,Bool.false_eq_true,List.length_cons,
        List.map_cons,List.sum_cons] at h ⊢ <;> omega

def witness (i : Fin w) : Source m w → Nat
  | .inr (.inl j) => if j = i then 1 else 0
  | _ => 0

def wk (t : Tree m w) (i : Fin w) := load t (witness i)

theorem witnessCount (t : Tree m w) (i : Fin w) :
    bill (dot (par t (.inl i))) (forest t) = wk t i := by
  rw [Cut.total]
  have a : (fun j => dot (par t (.inl i)) (Sum.inl j)) = witness i := by
    funext j
    rcases j with j|(_|_) <;> simp [dot,par,witness]
  rw [a]; simp [wk,par,dot,nilCost]

theorem readsAll (t : Tree m w) : ((List.finRange w).map (wk t)).sum = load t onlyWitness := by
  have a (s : List (Fin w)) :
      (s.map (wk t)).sum = load t (fun j => (s.map fun i => witness i j).sum) := by
    induction s with
    | nil => simp only [List.map_nil,List.sum_nil,zeroLoad]
    | cons i s ih => simp only [List.map_cons,List.sum_cons,loadAdd,ih,wk]
  rw [a]
  apply congrArg (load t)
  funext j
  rcases j with i|(i|i)
  · simp [witness,nilCost,onlyWitness]
  · exact dotSum _ (List.nodup_finRange w) i (List.mem_finRange i) (fun _ => 1)
      _ (by simp [witness]) (fun j hj => by simp [witness,hj.symm])
  · simp [witness,nilCost,onlyWitness]

def reused (t : Tree m w) := ((List.finRange w).filter (fun i => 2 ≤ wk t i)).length

theorem witnessFees (t : Tree m w) (d : Fin m) :
    charge use fee ((List.finRange w).map Sum.inl) (rules t d) + reused t ≤ load t onlyWitness := by
  rw [← readsAll]
  unfold charge reused
  generalize List.finRange w = l
  induction l with
  | nil => simp
  | cons i l ih =>
    have h := usesBound t d (.inl i)
    rw [witnessCount] at h
    rw [List.filter_cons,List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    have u : fee (Groups.count use (.inl i) (rules t d)) ≤ wk t i ∧
       (2 ≤ wk t i → fee (Groups.count use (.inl i) (rules t d)) + 1 ≤ wk t i) := by
      unfold fee; split <;> omega
    simp only [decide_eq_true_eq]
    split
    · next h => have := u.2 h; rw [List.length_cons];omega
    · omega

theorem aggregate {K} (t : Tree m w) (p : Packed K t) (d : Fin m) :
    charge use fee (parameters t) (rules t d) + reused t ≤
      supply t + cuts t + ((roots t).filter (loose t)).length := by
  have a := allFees t p d
  have b := witnessFees t d
  have k := Nat.add_le_add a b
  rw [supply,parameters,show ∀ s u : List (Param t), charge use fee (s++u) (rules t d) =
    charge use fee s (rules t d) + charge use fee u (rules t d) from by
      intro s u; simp [charge,List.sum_append]]
  exact Nat.le_trans (Nat.le_of_eq (by rw [Nat.add_comm _ (charge _ _ _ _),Nat.add_assoc]))
    (Nat.le_trans k (Nat.le_of_eq (by ac_rfl)))

end Sparse.Extract
#print axioms Sparse.Extract.dotSum
#print axioms Sparse.Extract.rootCount
#print axioms Sparse.Extract.positive
#print axioms Sparse.Extract.rootFee
#print axioms Sparse.Extract.allFees
#print axioms Sparse.Extract.witnessCount
#print axioms Sparse.Extract.readsAll
#print axioms Sparse.Extract.witnessFees
#print axioms Sparse.Extract.aggregate
