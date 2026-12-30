import Single

namespace Sparse.Witness
open Sparse.Cut Sparse.Pack Sparse.Extract Sparse.Elim Sparse.Groups
open scoped Classical
variable {m w M : Nat} {ι β : Type}

def onceW (t : Tree m w) : Label t → Bool
  | .inl (.inr (.inl i)) => decide (wk t i = 1)
  | _ => false

def mask (t : Tree m w) : Param t → Bool
  | .inl i => decide (wk t i = 1)
  | .inr _ => false

theorem one (t : Tree m w) : Single.SingleUse (first t) (onceW t) (forest t) := by
  rintro ((i|j|b)|k) h
  · contradiction
  · refine ⟨rfl,?_⟩
    simp [onceW] at h
    exact Nat.le_of_eq ((witnessCount t j).trans h)
  · contradiction
  · contradiction

theorem vary (t : Tree m w) (x : Fin m → Bool) (u : Param t → Bool)
    (success : ok (state t x u) (forest t))
    (l : List (Fin m → Bool)) (catalog : ∀ y, Accept (eval t) y → y ∈ l)
    (small : l.length ≤ 2^M) :
    ((guess t).filter (Single.differs (state t x u) (onceW t))).length ≤
      M + (pins (first t) (state t x u) (forest t)).length := by
  apply Nat.le_trans (Single.changesAll _ _ _ _)
  apply Nat.add_le_add _ (Nat.le_refl _)
  let ls := l.map fun y => state t y u
  refine Single.changedBound (one t) _ success (distinct t) ls M (by simpa [ls]) ?_
  intro v hv fix
  let y := fun i => v (raw t i)
  let z := fun i => v (par t (.inl i))
  let b := fun j => v (par t (.inr j))
  have e : v = env t y z b := by
    funext i
    match i with
    | .inl (.inl _) | .inl (.inr (.inl _)) | .inr _ => rfl
    | .inl (.inr (.inr c)) => exact fix (.inl (.inr (.inr c))) rfl rfl
  have a : Accept (eval t) y := by
    rw [e] at hv
    exact ⟨z,((graph t (feed y z) b).mp ((equations _ _).mp hv)).1⟩
  refine ⟨state t y u,List.mem_map.mpr ⟨y,catalog y a,rfl⟩,?_⟩
  rintro ((i|j)|k) h
  · rfl
  · contradiction
  · contradiction

def scrub (p : β → Bool) (r : Rule m β) : Rule m β where
  dst := r.dst
  src := r.src
  uses := fun i => if p i then 0 else r.uses i
  out := fun x z => r.out x (Single.clearOnce z p)
  loc := fun z => r.loc _
  agree := by
    intro x z u h
    apply r.agree
    intro i hi
    cases k : p i with
    | true => simp [Single.clearOnce,k]
    | false => simpa [Single.clearOnce,k] using h i (by simp [k,hi])

theorem stillFresh (p : β → Bool) (rs : List (Rule m β)) (h : fresh rs) :
    fresh (rs.map (scrub p)) := by
  refine ⟨by rw [List.map_map]; exact h.1,?_⟩
  intro i hi j hj
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
  exact h.2 a ha b hb

theorem countScrub (p : β → Bool) (rs : List (Rule m β)) (i : β) :
    count use i (rs.map (scrub p)) = if p i then 0 else count use i rs := by
  cases k : p i <;> simp [count,use,scrub,k,Function.comp_def,nilCost] <;> rfl

theorem applied (t : Tree m w) (x : Fin m → Bool) (u : Param t → Bool) :
    state t x (Single.clearOnce u (mask t)) = Single.clearOnce (state t x u) (onceW t) := by
  funext i
  match i with
  | .inl (.inl _) | .inl (.inr (.inl _)) | .inl (.inr (.inr _)) | .inr _ => rfl

theorem sumFlag (l : List ι) (f : ι → Bool) :
    (l.map fun i => Affine.bit (f i)).sum = (l.filter f).length := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,List.sum_cons,ih]; cases k : f i <;> simp [Affine.bit,k,Nat.add_comm]

theorem mistakes (t : Tree m w) (d : Fin m) (x : Fin m → Bool) (u : Param t → Bool) :
    (((rules t d).map (scrub (mask t))).map fun r => miss r x u).sum =
      ((guess t).filter (Single.differs (state t x u) (onceW t))).length := by
  rw [← sumFlag,rules,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  have h : state t x u r.1 = x (rule t d r).dst := by rw [← (belongs t d r hr).1];rfl
  change flag (x (rule t d r).dst ≠ ev (state t x (Single.clearOnce u (mask t))) r.2) = _
  rw [applied]
  simp [Single.differs,h,Affine.bit,flag]

end Sparse.Witness
#print axioms Sparse.Witness.one
#print axioms Sparse.Witness.vary
#print axioms Sparse.Witness.stillFresh
#print axioms Sparse.Witness.countScrub
#print axioms Sparse.Witness.applied
#print axioms Sparse.Witness.sumFlag
#print axioms Sparse.Witness.mistakes
