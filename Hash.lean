import Build

namespace Sparse.Inner
variable {n b : Nat}

def prepend (a : Bool) (v : Word b) : Word (b+1) := Fin.cases a v

def codes : (b : Nat) → List (Word b)
  | 0 => [fun _ => false]
  | b+1 => (codes b).map (prepend false) ++ (codes b).map (prepend true)

theorem sizeCodes (b : Nat) : (codes b).length = 2^b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [codes,ih,Nat.pow_succ]; omega

theorem includesCode (v : Word b) : v ∈ codes b := by
  induction b with
  | zero =>
    have e : v = fun _ => false := by funext i; exact Fin.elim0 i
    rw [codes,e]; simp
  | succ b ih =>
    let t := fun i : Fin b => v i.succ
    have e : prepend (v 0) t = v := by
      funext i
      cases i using Fin.cases <;> simp [prepend,t]
    rw [codes,List.mem_append]
    cases a : v 0
    · exact .inl (List.mem_map.mpr ⟨t,ih t,by rw [← a,e]⟩)
    · exact .inr (List.mem_map.mpr ⟨t,ih t,by rw [← a,e]⟩)

theorem distinctCodes (b : Nat) : (codes b).Nodup := by
  induction b with
  | zero => simp [codes]
  | succ b ih =>
    have h (a : Bool) : ((codes b).map (prepend a)).Nodup := by
      rw [List.Nodup,List.pairwise_map]
      apply List.Pairwise.imp _ ih
      intro u v h e
      apply h
      funext i
      simpa [prepend] using congrFun e i.succ
    rw [codes,List.nodup_append]
    refine ⟨h _,h _,?_⟩
    intro x hx y hy e
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    have k := congrFun e 0
    simp [prepend] at k

open scoped Classical
noncomputable section

def members (l : List (Fin n)) (col : Fin n → Word b) (c : Word b) :=
  l.filter (fun i => decide (col i = c))

theorem groupSum (l : List (Fin n)) (col : Fin n → Word b) :
    ((codes b).map fun c => (members l col c).length).sum = l.length := by
  have count (x : Word b) (s : List (Word b)) (nd : s.Nodup) :
      (s.map (fun c => if x = c then 1 else 0)).sum = if x ∈ s then 1 else 0 := by
    induction s with
    | nil => simp
    | cons c s ih =>
      obtain ⟨u,v⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,List.sum_cons,ih v]
      by_cases h : x = c
      · subst x; simp [u]
      · simp [h]
  induction l with
  | nil => simp [members]; induction codes b <;> simp_all
  | cons i l ih =>
    have a (s : List (Word b)) :
        (s.map fun c => (members (i::l) col c).length).sum =
        (s.map (fun c => if col i = c then 1 else 0)).sum +
        (s.map fun c => (members l col c).length).sum := by
      induction s with
      | nil => rfl
      | cons c s k =>
        have eq : (members (i::l) col c).length =
            (if col i = c then 1 else 0) + (members l col c).length := by
          by_cases h : col i = c <;> simp [members,h,Nat.add_comm]
        rw [List.map_cons,List.sum_cons,k,eq,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
        omega
    rw [a,count _ _ (distinctCodes b),ite_eq_left (includesCode _),ih,List.length_cons,Nat.add_comm]

def group (l : List (Fin n)) (col : Fin n → Word b) (c : Word b) :=
  parity (fun i x => x i) (members l col c)

def hash (l : List (Fin n)) (col : Fin n → Word b) (x : Word n) (j : Fin b) :=
  parity (group l col) ((codes b).filter (fun c => c j)) x

theorem hashSize (l : List (Fin n)) (col : Fin n → Word b) (tab : Table b) :
    Small (l.length + b * 2^b + 3*(2^b-1)) (fun x => tab (hash l col x)) := by
  obtain ⟨s,u,inc,all⟩ := many (initial n) (codes b) (group l col)
    (fun c => (members l col c).length) (by
      intro i _ t h
      exact parityBuild t _ _ (h _ (.inr ⟨false,rfl⟩)) (fun j _ => h _ (.inl ⟨j,rfl⟩)))
  rw [groupSum] at u
  let cost := fun j => ((codes b).filter fun c => c j).length
  obtain ⟨v,w,ext,k⟩ := many s (List.finRange b) (fun j x => hash l col x j) cost (by
    intro i _ t h
    exact parityBuild t _ _ (h _ (inc _ (.inr ⟨false,rfl⟩)))
      (fun c _ => h _ (all c (includesCode c))))
  have a := budget (List.finRange b) cost (2^b)
    (fun j _ => Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (sizeCodes b)))
  simp only [total,List.length_finRange] at a
  have z := lookupBuild (hash l col) tab (List.finRange b) (fun _ => false) v
    (fun d => ext _ (inc _ (.inr ⟨d,rfl⟩))) (fun i => k i (List.mem_finRange i))
  rw [List.length_finRange] at z
  apply finish (.thenDo (.thenDo u w (l:=l.length+b*2^b) (by omega)) z (Nat.le_refl _))
  left
  funext x; simp [partialLookup]

theorem pushGroup (l : List (Fin n)) (col : Fin n → Word b) (i : Fin n)
    (s : List (Word b)) (nd : s.Nodup) (x : Word n) :
    parity (group (i::l) col) s x =
      ((if col i ∈ s then x i else false) ^^ parity (group l col) s x) := by
  induction s with
  | nil => simp [parity]
  | cons c s ih =>
    obtain ⟨notin,h⟩ := List.nodup_cons.mp nd
    have k : group (i::l) col c x =
        ((if col i = c then x i else false) ^^ group l col c x) := by
      by_cases e : col i = c <;> simp [group,members,e,parity]
    rw [parity,k,ih h,parity]
    by_cases e : col i = c
    · simp [e,notin]
    · simp [e,Bool.xor_left_comm]

theorem linear (l : List (Fin n)) (col : Fin n → Word b) (i : Fin n)
    (x : Word n) (j : Fin b) :
    hash (i::l) col x j = ((x i && col i j) ^^ hash l col x j) := by
  unfold hash
  rw [pushGroup _ _ _ _ ((distinctCodes b).filter _)]
  simp [includesCode]
  cases col i j <;> simp

theorem nullHash (col : Fin n → Word b) (x : Word n) (j : Fin b) :
    hash [] col x j = false := by
  unfold hash
  induction ((codes b).filter (fun c => c j)) with
  | nil => rfl
  | cons a l ih => simp [parity,group,members] at *; exact ih

end
end Sparse.Inner
#print axioms Sparse.Inner.sizeCodes
#print axioms Sparse.Inner.includesCode
#print axioms Sparse.Inner.distinctCodes
#print axioms Sparse.Inner.groupSum
#print axioms Sparse.Inner.hashSize
#print axioms Sparse.Inner.pushGroup
#print axioms Sparse.Inner.linear
#print axioms Sparse.Inner.nullHash
