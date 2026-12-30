import Rules
import Edits

namespace Sparse.Name
open Sparse.Affine
variable {n K D e : Nat} {α : Type}

structure Promotion (n K : Nat) where
  keys : List (Fin n)
  distinct : keys.Nodup
  mask : Fin n → Vec n → Mask
  sites : Fin n → List (Fin n)
  small : ∀ i ∈ keys, (sites i).length ≤ K
  reads : ∀ i ∈ keys, Local (sites i) (mask i)
  fresh : ∀ i ∈ keys, ∀ j ∈ keys, j ∉ sites i

def plan (r : Promotion n K) : Round n K :=
  ⟨r.keys,r.distinct,fun i x => r.mask i x false,r.sites,r.small,
    fun i hi x y h => congrFun (r.reads i hi x y h) false,r.fresh⟩

def cost (r : Promotion n K) (x z : Vec n) :=
  (r.keys.map fun i => bit (x i ^^ r.mask i x (z i))).sum

def overwrite (r : Promotion n K) (x z : Vec n) : Vec n :=
  fun i => if i ∈ r.keys then z i else x i

def advance (r : Promotion n K) (x : Vec n) := batch (plan r) r.keys x

def differences (r : Promotion n K) (x z : Vec n) :=
  r.keys.filter fun i => advance r x i ^^ z i

theorem lengthDiff (r : Promotion n K) (x z : Vec n) :
    (differences r x z).length =
      (r.keys.map fun i => bit (proxy (r.mask i x) (x i) ^^ z i)).sum := by
  suffices h : ∀ s : List (Fin n), s ⊆ r.keys →
      (s.filter fun i => advance r x i ^^ z i).length =
      (s.map fun i => bit (proxy (r.mask i x) (x i) ^^ z i)).sum from h _ (fun _ k => k)
  intro s sub
  induction s with
  | nil => rfl
  | cons i s ih =>
    have hi := sub (List.mem_cons_self)
    specialize ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    have k : advance r x i = proxy (r.mask i x) (x i) := by simp [advance,batch,hi,plan,proxy]
    rw [k]
    cases a : proxy (r.mask i x) (x i) ^^ z i <;> simp [bit,ih,Nat.add_comm]

theorem keep (r : Promotion n K) (x v z : Vec n) (ed : List (Fin n))
    (agree : ∀ i, i ∉ ed → x i = v i) :
    ∀ i, i ∉ differences r x z ++ ed → advance r x i = overwrite r v z i := by
  intro i hi
  simp only [List.mem_append,not_or] at hi
  by_cases h : i ∈ r.keys
  · have a : (advance r x i ^^ z i) ≠ true := fun k => hi.1 (List.mem_filter.mpr ⟨h,k⟩)
    rw [overwrite,ite_eq_left h]
    cases u : advance r x i <;> cases w : z i <;> simp_all
  · simp [advance,batch,overwrite,h,agree i hi.2]

theorem batchCost {p : Law (Vec n)} {q : Law α} {raw : α → Vec n}
    (r : Promotion n K) (hp : Fair p) (law : Close p q raw (K+1) e)
    (z : α → Vec n) :
    q.M (fun a => (differences r (raw a) (z a)).length) ≤
      3*q.M (fun a => cost r (raw a) (z a)) + r.keys.length*(3*e) := by
  simp only [lengthDiff,cost]
  suffices h : ∀ s : List (Fin n), s ⊆ r.keys →
      q.M (fun a => (s.map fun i => bit (proxy (r.mask i (raw a)) (raw a i) ^^ z a i)).sum) ≤
      3*q.M (fun a => (s.map fun i => bit (raw a i ^^ r.mask i (raw a) (z a i))).sum)
        + s.length*(3*e) from h _ (fun _ m => m)
  intro s sub
  induction s with
  | nil => simp [constM]
  | cons i s ih =>
    have hi := sub (List.mem_cons_self)
    specialize ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    have lim := r.small i hi
    have a := promote (raw:=raw) (q:=q) hp i _ _ (r.reads i hi) (r.fresh i hi i hi)
      (fun a => z a i) e (fun s h => law s (by omega))
    simp only [List.map_cons,List.sum_cons,q.add,List.length_cons]
    rw [Nat.succ_mul s.length]
    omega

end Sparse.Name
#print axioms Sparse.Name.lengthDiff
#print axioms Sparse.Name.keep
#print axioms Sparse.Name.batchCost
