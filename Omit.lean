import Collision

namespace Sparse.Inner
open Sparse.Affine
variable {n b : Nat} {α : Type}

def shiftBy (s i : Fin n) : Fin n :=
  ⟨if s.val+i.val < n then s.val+i.val else s.val+i.val-n,by split <;> omega⟩

def back (s i : Fin n) : Fin n :=
  ⟨if s.val ≤ i.val then i.val-s.val else i.val+n-s.val,by split <;> omega⟩

theorem undo (s i : Fin n) : shiftBy s (back s i) = i := by
  apply Fin.ext
  simp only [shiftBy,back]
  split <;> split <;> omega

theorem inject (s i j : Fin n) (h : shiftBy s i = shiftBy s j) : i = j := by
  have k := congrArg Fin.val h
  simp only [shiftBy] at k
  split at k <;> split at k <;> omega

def retained (q : Nat) (s : Fin n) := ((List.finRange n).drop q).map (shiftBy s)

theorem retainSize (q : Nat) (s : Fin n) : (retained q s).length = n-q := by
  simp [retained]

theorem retainND (q : Nat) (s : Fin n) : (retained q s).Nodup := by
  rw [retained,List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp _ (show ((List.finRange n).drop q).Nodup from (List.nodup_finRange n).drop)
  intro i j h e
  exact h (inject s i j e)

def absent (q : Nat) (i s : Fin n) := decide (i ∉ retained q s)

theorem omitCount (q : Nat) (i : Fin n) :
    ((List.finRange n).filter (absent q i)).length ≤ q := by
  let ss := (List.finRange n).filter (absent q i)
  have nd : (ss.map (fun s => back s i)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp _ ((List.nodup_finRange n).filter (absent q i))
    intro s t ne e
    apply ne
    apply inject (back s i)
    have comm (u v : Fin n) : shiftBy u v = shiftBy v u := by
      simp [shiftBy,Nat.add_comm]
    rw [comm _ s,comm _ t,undo,e,undo]
  have sub : ss.map (fun s => back s i) ⊆ (List.finRange n).take q := by
    intro j hj
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hj
    have a := (List.mem_filter.mp hs).2
    simp only [absent,decide_eq_true_eq] at a
    have k : back s i ∈ (List.finRange n).take q ++ (List.finRange n).drop q := by simp
    rcases List.mem_append.mp k with h|h
    · exact h
    · exact False.elim (a (List.mem_map.mpr ⟨_,h,undo s i⟩))
  have h := nd.length_le_of_subset sub
  rw [List.length_map,List.length_take] at h
  exact Nat.le_trans h (Nat.min_le_left _ _)

def uniformOn (l : List α) : Law α where
  M := total l
  add := by
    intro f g
    unfold total
    induction l <;> simp_all <;> omega
  scale := by
    intro f k
    unfold total
    induction l <;> simp_all [Nat.add_mul]
  mono := by
    intro f g h
    unfold total
    induction l with
    | nil => exact Nat.le_refl _
    | cons i l ih => exact Nat.add_le_add (h i) ih

theorem sizeList (l : List α) : mass (uniformOn l) = l.length := by
  change total l (fun _ => 1) = _
  unfold total
  induction l <;> simp_all [Nat.add_comm]

theorem frequency (l : List α) (f : α → Bool) :
    (uniformOn l).M (fun i => bit (f i)) = (l.filter f).length := by
  change total l _ = _
  unfold total
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,List.sum_cons,ih]; cases h : f i <;> simp [h,bit,Nat.add_comm]

abbrev Seed (n b : Nat) := Fin n × Matrix n b

def seeds (n b : Nat) := Affine.cross (uniformOn (List.finRange n))
  (random (matrixSites n b)) Prod.mk

theorem massSeeds (n b : Nat) :
    mass (seeds n b) = n * mass (random (matrixSites n b)) := by
  rw [seeds,crossMass,sizeList,List.length_finRange]

noncomputable def key (q : Nat) (w : Seed n b) := hash (retained q w.1) (asCol w.2)

theorem collide (q : Nat) (x y : Word n) (ne : x ≠ y) (b : Nat) :
    (seeds n b).M (fun w => collision (retained q w.1) x y w.2) * 2^b ≤
      (n + q*2^b) * mass (random (matrixSites n b)) := by
  obtain ⟨i,hi⟩ := Classical.not_forall.mp (show ¬∀ i, x i = y i from fun e => ne (funext e))
  let p := random (matrixSites n b)
  let r := uniformOn (List.finRange n)
  have h (s : Fin n) :
      p.M (collision (retained q s) x y) * 2^b ≤
        mass p + bit (absent q i s) * (2^b * mass p) := by
    by_cases m : i ∈ retained q s
    · have h := collisionBound _ (retainND q s) x y i m hi b
      exact Nat.le_trans h (Nat.le_add_right _ _)
    · have k := p.mono (collision (retained q s) x y) (fun _ => 1) (by
        intro z; unfold collision; split <;> omega)
      have w := Nat.mul_le_mul_right (2^b) k
      simp only [absent,m,not_false_eq_true,decide_true,bit,↓reduceIte,Nat.one_mul]
      change _ ≤ mass p * 2^b at w
      rw [Nat.mul_comm (2^b)]
      omega
  have z := r.mono _ _ h
  rw [r.scale,r.add,constM,r.scale] at z
  have a : mass r = n := by rw [sizeList,List.length_finRange]
  have c : r.M (fun s => bit (absent q i s)) ≤ q := by
    rw [frequency]; exact omitCount _ _
  rw [a] at z
  rw [Nat.add_mul,Nat.mul_assoc q]
  exact Nat.le_trans z (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ c))

end Sparse.Inner
#print axioms Sparse.Inner.undo
#print axioms Sparse.Inner.inject
#print axioms Sparse.Inner.retainSize
#print axioms Sparse.Inner.retainND
#print axioms Sparse.Inner.omitCount
#print axioms Sparse.Inner.sizeList
#print axioms Sparse.Inner.frequency
#print axioms Sparse.Inner.massSeeds
#print axioms Sparse.Inner.collide
