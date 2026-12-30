import BlindCount

namespace Sparse.Neighborhood
open Sparse.Affine Sparse.Name
variable {n j K : Nat}

def inner (b : Board n j K) (p : Profile b) := ((List.finRange n).filter p.internal).length

def useAt (b : Board n j K) (p : Profile b) (c : Fin j) (i : Fin n) :=
  (!p.internal i) && b.ord i && decide (i ∈ b.sites c)

def exterior (b : Board n j K) (p : Profile b) (c : Fin j) :=
  (List.finRange n).filter (useAt b p c)

theorem subSites (b : Board n j K) (p : Profile b) (c : Fin j) :
    exterior b p c ⊆ b.sites c := by
  intro i hi
  simp [exterior,useAt] at hi
  exact hi.2

theorem lengthBound (b : Board n j K) (p : Profile b) (c : Fin j) :
    (exterior b p c).length ≤ K :=
  Nat.le_trans (List.Nodup.length_le_of_subset ((List.nodup_finRange n).filter (useAt b p c)) (subSites b p c)) (b.width c)

theorem blindLocal (b : Board n j K) (c : Fin j) (s : List (Fin n)) :
    Local (b.sites c) (fun x => blind (b.out c) x s) := by
  intro x y h
  have e : delta (b.out c) x = delta (b.out c) y := by
    funext i
    have d := b.loc c (toggle x i) (toggle y i) (fun k hk => by simp [toggle,h k hk])
    rw [delta,delta,d,b.loc c x y h]
  simp only [blind,sensitive,e]

def fee (b : Board n j K) (p : Profile b) (c : Fin j) : Charge n K K where
  sites := b.sites c
  resampled := exterior b p c
  cost x := blind (b.out c) x (exterior b p c)
  size := b.width c
  count := lengthBound b p c
  locality := blindLocal _ _ _
  bounded _ := Nat.le_trans (Nat.sub_le _ _) (lengthBound b p c)

def fees (b : Board n j K) (p : Profile b) := (List.finRange j).map (fee b p)

theorem blindSum (b : Board n j K) (c : Fin j) (x : Vec n) (s : List (Fin n)) :
    blind (b.out c) x s = (s.map fun i => hidden b x i c).sum := by
  suffices sensitive (b.out c) x s + (s.map fun i => hidden b x i c).sum = s.length by
    unfold blind;omega
  unfold sensitive
  rw [← plus]
  induction s with
  | nil => rfl
  | cons i s ih =>
    have u : delta (b.out c) x i + hidden b x i c = 1 := by
      unfold hidden delta bit;split <;> decide
    rw [List.map_cons,List.sum_cons,ih,u,List.length_cons,Nat.add_comm]

def contribution (b : Board n j K) (p : Profile b) (x : Vec n) (i : Fin n) (c : Fin j) :=
  if useAt b p c i then hidden b x i c else 0

theorem column (b : Board n j K) (p : Profile b) (x : Vec n) (i : Fin n) :
    tax b p x i = bit (p.internal i) + ((List.finRange j).map (contribution b p x i)).sum := by
  have zero (s : List (Fin j)) : (s.map fun _ => 0).sum = (0:Nat) := by
    induction s <;> simp_all
  rw [restrict _ (fun c => decide (i ∈ b.sites c)) _ (by
    intro c h; simp [contribution,useAt,h])]
  rw [show contribution b p x i = fun c => if useAt b p c i then hidden b x i c else 0 from rfl]
  unfold tax readers
  cases a : p.internal i <;> cases u : b.ord i <;>
    simp [bit,useAt,a,u,zero]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  have k := of_decide_eq_true (List.mem_filter.mp hc).2
  simp [k]

theorem row (b : Board n j K) (p : Profile b) (x : Vec n) (c : Fin j) :
    ((List.finRange n).map fun i => contribution b p x i c).sum = (fee b p c).cost x := by
  rw [restrict _ (useAt b p c) _ (fun i h => by simp [contribution,h])]
  change _ = blind (b.out c) x (exterior b p c)
  rw [blindSum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  simp [contribution,(List.mem_filter.mp hi).2]

theorem totalCap (b : Board n j K) (p : Profile b) (x : Vec n) :
    inner b p + total (fees b p) x ≤ j + K*(badList b).length := by
  have z := budget b p x
  have a : tax b p x = fun i =>
      bit (p.internal i) + ((List.finRange j).map (contribution b p x i)).sum :=
    funext (column b p x)
  rw [a,plus,countTrue,transpose] at z
  simp only [row] at z
  simpa only [inner,total,fees,List.map_map,Function.comp_def] using z

end Sparse.Neighborhood
#print axioms Sparse.Neighborhood.subSites
#print axioms Sparse.Neighborhood.lengthBound
#print axioms Sparse.Neighborhood.blindLocal
#print axioms Sparse.Neighborhood.blindSum
#print axioms Sparse.Neighborhood.column
#print axioms Sparse.Neighborhood.row
#print axioms Sparse.Neighborhood.totalCap
