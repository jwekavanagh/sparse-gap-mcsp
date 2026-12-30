import Keep

namespace Sparse.Select
open Sparse.Stage Sparse.Cut Sparse.Pack Sparse.Elim
open scoped Classical
variable {β ι : Type}

theorem reps (f : β → ι) (l : List β) :
    ∃ xs : List β, xs.Sublist l ∧ (xs.map f).Nodup ∧ ∀ v ∈ l, f v ∈ xs.map f := by
  induction l with
  | nil => exact ⟨[],.slnil,.nil,by simp⟩
  | cons v l ih =>
    obtain ⟨xs,sub,nd,h⟩ := ih
    by_cases b : f v ∈ xs.map f
    · exact ⟨xs,sub.cons _,nd,List.forall_mem_cons.mpr ⟨b,h⟩⟩
    exact ⟨v::xs,sub.cons_cons _,List.nodup_cons.mpr ⟨b,nd⟩,
      List.forall_mem_cons.mpr ⟨List.mem_cons_self,fun i hi => List.mem_cons_of_mem _ (h i hi)⟩⟩

theorem coverBy (l : List β) (ks : List ι) (f : ι → β → Nat) (b : Nat)
    (active : ∀ v ∈ l, ∃ i ∈ ks, 1 ≤ f i v)
    (cost : ∀ i ∈ ks, sum l (f i) ≤ b) : l.length ≤ ks.length*b := by
  have h : l.length ≤ sum l (fun v => sum ks (fun i => f i v)) := by
    clear cost
    induction l with
    | nil => exact .refl
    | cons v l ih =>
      rw [List.forall_mem_cons] at active
      obtain ⟨i,hi,w⟩ := active.1
      have k : 1 ≤ sum ks (fun j => f j v) := Nat.le_trans w (part _ i (fun j => f j v) hi)
      specialize ih active.2
      change l.length+1 ≤ sum ks (fun j => f j v) + sum l _
      omega
  rw [← Stage.swap ks l f] at h
  apply Nat.le_trans h
  clear active h
  induction ks with
  | nil => simp [sum]
  | cons i ks ih =>
    rw [List.forall_mem_cons] at cost
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add cost.1 (ih cost.2)

variable {n w d : Nat} {t : Chain (Source n w)} {gs : List (Guard (Label t))}
    {ws : List (Write (Label t))}

noncomputable def hits (i : Label t) (v : Write (Label t)) := weight (atom i) v.item.2

theorem gateLoad (r : Run (variableSite t) (first t) (indexed t) gs ws d) (j : Wire t) :
    sum ws (hits (.inr j)) ≤ degree t j + 1 := by
  obtain ⟨b,c⟩ := gateSplit r j
  have k := pay Prod.snd (atom (.inr j)) ws r.2.2.2.1
  simp only [List.map_map,Function.comp_def] at k
  unfold sum hits
  rw [← k]
  omega

theorem askBound (a : Tariff t) (r : Run (variableSite t) (first t) (indexed t) gs ws d)
    {xs keep ask : List (Write (Label t))} {bad : List (List (Write (Label t)))}
    (sub : xs.Sublist ws) (p : Parts (unpaid a) (regular t a.u) xs keep ask bad) :
    ∃ sel : List (Write (Label t)), sel.Sublist ask ∧ (sel.map (unpaid a)).Nodup ∧ ask.length ≤ sel.length*9 := by
  obtain ⟨sel,h,nd,all⟩ := reps (unpaid a) ask
  refine ⟨sel,h,nd,?_⟩
  let f := fun v w => sum (unpaid a v) (fun i => hits i w)
  apply coverBy ask sel f 9
  · intro v hv
    obtain ⟨i,e,_⟩ := requestKind a p v hv
    obtain ⟨w,hw,b⟩ := List.mem_map.mp (all _ hv)
    refine ⟨w,hw,?_⟩
    have g : i ∈ leaves v.item.2 :=
      (List.mem_filter.mp (show i ∈ unpaid a v by simp [e])).1
    have k : 0 < hits i v := Extract.used _ _ g
    simp [f,b,e,sum]
    omega
  intro v hv
  obtain ⟨i,b,g⟩ := requestKind a p v (h.subset hv)
  cases i with
  | inl => contradiction
  | inr j =>
    have k := gateLoad r j
    have e := g.2.2.1
    have u : sum ask (hits (.inr j)) ≤ sum ws (hits (.inr j)) := by
      have z : sum xs (hits (.inr j)) ≤ sum ws (hits (.inr j)) :=
        Sparse.Split.costSub _ _ _ sub
      have l := Groups.sumPerm (p.perm.map (hits (.inr j)))
      unfold sum at *
      simp only [List.map_append,List.sum_append] at l
      omega
    have eq : f v = hits (.inr j) := by funext l; simp [f,b,sum]
    rw [eq]
    omega

end Sparse.Select
#print axioms Sparse.Select.reps
#print axioms Sparse.Select.coverBy
#print axioms Sparse.Select.gateLoad
#print axioms Sparse.Select.askBound
