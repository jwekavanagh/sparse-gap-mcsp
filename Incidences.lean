import Segment

namespace Sparse.Fold
open Sparse.Affine Sparse.Neighborhood Sparse.Specialize Sparse.Assembly
variable {n j K : Nat}

theorem localOut (s : Segment n) : Local (args s) (interpret s) := by
  intro x y eq
  funext h
  induction s with
  | hole => rfl
  | closed e => exact Cut.frozen e y x eq
  | neg a ih => exact congrArg Bool.not (ih eq)
  | gate g a e ih =>
    rw [args,List.forall_mem_append] at eq
    simp only [interpret,ih eq.1,Cut.frozen e y x eq.2]

def uses (s : Fin j → Segment n) (i : Fin n) :=
  ((List.finRange j).map fun c => (args (s c)).count i).sum

structure Pieces (n j K : Nat) where
  s : Fin j → Segment n
  ord : Fin n → Bool
  size : ∀ c, (args (s c)).length ≤ K
  limit : ∀ i, ord i = true → uses s i ≤ 2

theorem incidenceCount (s : Fin j → Segment n) (i : Fin n) (cs : List (Fin j)) :
    (cs.filter fun c => decide (i ∈ args (s c))).length ≤
      (cs.map fun c => (args (s c)).count i).sum ∧
    (∀ c ∈ cs, 2 ≤ (args (s c)).count i →
      (cs.filter fun c => decide (i ∈ args (s c))).length <
        (cs.map fun c => (args (s c)).count i).sum) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons,List.sum_cons,List.filter_cons,List.forall_mem_cons]
    have pos := List.count_pos_iff (a:=i) (l:=args (s c))
    by_cases m : i ∈ args (s c)
    · have p := pos.mpr m
      simp only [decide_eq_true_eq,m,↓reduceIte,List.length_cons]
      exact ⟨by omega,by intro u;omega,fun d hd h => by have := ih.2 d hd h;omega⟩
    simp only [decide_eq_true_eq,m,↓reduceIte]
    have p := mt pos.mp m
    exact ⟨by omega,by intro u;omega,fun d hd h => by have := ih.2 d hd h;omega⟩

def board (a : Pieces n j K) : Board n j K where
  sites c := args (a.s c)
  out c := interpret (a.s c)
  loc c := localOut (a.s c)
  ord := a.ord
  width := a.size
  twice i h := Nat.le_trans (incidenceCount a.s i _).1 (a.limit i h)

def prof (a : Pieces n j K) : Profile (board a) where
  internal i := a.ord i && decide ((readers (board a) i).length = 1)
  legal i hi := by simp at hi;exact hi

theorem uniqueExternal (a : Pieces n j K) (c : Fin j) :
    ((args (a.s c)).filter (useAt (board a) (prof a) c)).Nodup := by
  apply List.nodup_iff_count.mpr
  intro i
  by_cases t : useAt (board a) (prof a) c i = true
  ·   rw [List.count_filter t]
      have u : (prof a).internal i = false ∧ a.ord i = true ∧ i ∈ args (a.s c) := by
        simp [useAt,and_assoc] at t;exact t
      have h := a.limit i u.2.1
      have r : 0 < (readers (board a) i).length :=
        List.length_pos_of_mem ((sees _ _ c).mpr u.2.2)
      have ne : (readers (board a) i).length ≠ 1 := by
        intro eq
        have g := u.1
        simp [prof,eq,u.2.1] at g
      apply Classical.byContradiction;intro z
      have l : (readers (board a) i).length < uses a.s i :=
        (incidenceCount a.s i _).2 c (List.mem_finRange c) (by omega)
      omega
  · rw [List.count_eq_zero_of_not_mem (by simp [t])];omega

def design (a : Pieces n j K) : Design (board a) (prof a) where
  layer c x := simplify (useAt (board a) (prof a) c) x (a.s c)
  exactAt c x := interpretAt _ _ _
  stable c x y h := fixed _ _ _ _ (fun i hi k => h i hi (fun z => by
    rw [(List.mem_filter.mp z).2] at k;contradiction))
  unique c x := (uniqueExternal a c).sublist (survivors _ _ _)
  live c x := by
    intro i hi
    exact List.mem_filter.mpr ⟨List.mem_finRange i,
      (List.mem_filter.mp ((survivors _ _ _).subset hi)).2⟩

end Sparse.Fold
#print axioms Sparse.Fold.localOut
#print axioms Sparse.Fold.incidenceCount
#print axioms Sparse.Fold.uniqueExternal
