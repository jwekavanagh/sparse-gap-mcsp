import Specialize
import Groups

namespace Sparse.Assembly
open Sparse.Affine Sparse.Name Sparse.Neighborhood Sparse.Specialize
variable {n j K : Nat} {b : Board n j K} {p : Profile b}

inductive Tree (j : Nat) where
  | base (c : Fin j)
  | join (c : Fin j) (g : Bool → Bool → Bool) (l r : Tree j)

def nodes : Tree j → List (Fin j × Bool)
  | .base c => [(c,false)]
  | .join c _ l r => (c,true) :: (nodes l ++ nodes r)

def root : Tree j → Fin j
  | .base c | .join c _ _ _ => c

def eval (b : Board n j K) (h : Fin j → Bool) (y : Vec n) : Tree j → Bool
  | .base c => b.out c y (h c)
  | .join c g l r => b.out c y (g (eval b h y l) (eval b h y r))

def linked (b : Board n j K) (h : Fin j → Bool) (x : Vec n) : Tree j → Prop
  | .base _ => True
  | .join c g l r => h c = g (b.out (root l) x (h (root l))) (b.out (root r) x (h (root r))) ∧
    linked b h x l ∧ linked b h x r

def compile (d : Design b p) (h : Fin j → Bool) (x : Vec n) : Tree j → Cluster n
  | .base c => .base (d.layer c x) (h c)
  | .join c g l r => .join (d.layer c x) g (compile d h x l) (compile d h x r)

theorem transfer (d : Design b p) (h : Fin j → Bool) (x y : Vec n)
    (fix : ∀ c, sameFixed b p c y x) (t : Tree j) :
    output y (compile d h x t) = eval b h y t := by
  induction t with
  | base c => simp only [output,compile,eval,← d.stable c y x (fix c),d.exactAt]
  | join c g l r ih il =>
    simp only [compile,output,eval,← d.stable c y x (fix c),d.exactAt,ih,il]

theorem liftTree (b : Board n j K) (h : Fin j → Bool) (x y : Vec n)
    (same : ∀ c, b.out c y (h c) = b.out c x (h c)) (t : Tree j) (ok : linked b h x t) :
    eval b h y t = b.out (root t) x (h (root t)) := by
  induction t with
  | base c => exact same c
  | join c g l r ih il =>
    rw [eval,ih ok.2.1,il ok.2.2,← ok.1]
    exact same c

theorem ready (d : Design b p) (h : Fin j → Bool) (x : Vec n) (t : Tree j) :
    clean K (compile d h x t) ∧ positions (compile d h x t) = (nodes t).length := by
  induction t with
  | base c => exact ⟨properAt d c x,rfl⟩
  | join c g l r a z =>
    refine ⟨⟨properAt d c x,a.1,z.1⟩,?_⟩
    simp only [compile,positions,nodes,List.length_cons,List.length_append,a.2,z.2];omega

def index (ts : List (Tree j)) := ts.flatMap nodes

def layerRates (d : Design b p) (x : Vec n) (a : Fin j × Bool) :=
  rate K x a.2 (d.layer a.1 x)

theorem flattenOne (d : Design b p) (h : Fin j → Bool) (x : Vec n) (t : Tree j)
    (f : Rate → Nat) (add : ∀ a z, f (combine a z) = f a + f z) :
    f (aggregate K x (compile d h x t)) = ((nodes t).map fun a => f (layerRates d x a)).sum := by
  induction t with
  | base c => simp [compile,aggregate,nodes,layerRates]
  | join c g l r ih iz =>
    simp only [compile,aggregate,add,ih,iz,nodes,List.map_cons,List.map_append,
      List.sum_cons,List.sum_append,layerRates,Nat.add_assoc]

theorem flatten (d : Design b p) (h : Fin j → Bool) (x : Vec n) (ts : List (Tree j))
    (f : Rate → Nat) (add : ∀ a z, f (combine a z) = f a + f z) (zero : f ⟨0,0,0,0⟩ = 0) :
    f (rates K x (ts.map (compile d h x))) =
      ((index ts).map fun a => f (layerRates d x a)).sum := by
  unfold index
  induction ts with
  | nil => exact zero
  | cons t ts ih =>
    rw [List.map_cons,rates,add,flattenOne d h x t f add,ih,List.flatMap_cons,
      List.map_append,List.sum_append]

def charges (d : Design b p) (ts : List (Tree j)) := (index ts).map fun a => bill d a.1 a.2

def spans (ts : List (Tree j)) := ((index ts).map Prod.fst).Perm (List.finRange j)

theorem prices (d : Design b p) (h : Fin j → Bool) (x : Vec n) (ts : List (Tree j))
    (perm : spans ts) :
    let r := rates K x (ts.map (compile d h x))
    r.actual = Name.total (charges d ts) x ∧ r.mean = average (charges d ts) x ∧
      r.blindMean ≤ average (fees b p) x := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [flatten _ _ _ _ Rate.actual (fun _ _ => rfl) rfl,Name.total,charges,List.map_map];rfl
  · rw [flatten _ _ _ _ Rate.mean (fun _ _ => rfl) rfl,average,charges,List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun a _ => netAt d a.1 a.2 x))
  · rw [flatten _ _ _ _ Rate.blindMean (fun _ _ => rfl) rfl,average,fees,List.map_map]
    have a := Sparse.Groups.sumPerm (List.Perm.map ((fun f => avg f x) ∘ fee b p) perm)
    rw [← a,List.map_map]
    exact monotone _ _ _ (fun a => blindAt d a.1 a.2 x)

end Sparse.Assembly
#print axioms Sparse.Assembly.transfer
#print axioms Sparse.Assembly.liftTree
#print axioms Sparse.Assembly.ready
#print axioms Sparse.Assembly.flattenOne
#print axioms Sparse.Assembly.flatten
#print axioms Sparse.Assembly.prices
