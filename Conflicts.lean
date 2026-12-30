import Growth

namespace Sparse.Name
open Sparse.Affine
variable {n K D R B j d e : Nat} {α : Type}

def certain (i : Fin n) (g : Vec n → Bool) (s : List (Fin n))
    (loc : Local s g) (size : s.length+1 ≤ K) : Charge n K 1 where
  sites := i::s
  resampled := []
  cost := fun x => bit (x i ^^ g x)
  size := size
  count := Nat.zero_le _
  locality := by
    intro x y k
    rw [List.forall_mem_cons] at k
    simp only [k.1,loc x y k.2]
  bounded := by intro x;unfold bit;split <;> decide

def halfCost (c : Charge n K 1) :=
  ∀ p : Law (Vec n), Fair p → mass p ≤ 2*p.M c.cost

theorem halfCertain (i : Fin n) (g : Vec n → Bool) (s : List (Fin n))
    (loc : Local s g) (size : s.length+1 ≤ K) (fresh : i ∉ s) :
    halfCost (certain i g s loc size) := by
  intro p hp
  let f := (certain i g s loc size).cost
  have u (x : Vec n) : 1 ≤ f x + f (toggle x i) := by
    change 1 ≤ bit (x i ^^ g x) + bit (toggle x i i ^^ g (toggle x i))
    rw [insensitive loc x i fresh]
    simp only [toggle,↓reduceIte]
    cases x i <;> cases g x <;> decide
  have a := p.mono _ _ u
  rw [constM,p.add,hp i f] at a
  change mass p ≤ 2*p.M f
  omega

def couple (i l : Fin n) (g h : Vec n → Mask) (s : List (Fin n))
    (u : Local s g) (v : Local s h) (size : s.length+2 ≤ K) : Charge n K 1 where
  sites := i::l::s
  resampled := []
  cost := paired i l g h
  size := size
  count := Nat.zero_le _
  locality := by
    intro x y k
    simp only [List.forall_mem_cons] at k
    unfold paired
    rw [k.1,k.2.1,u x y k.2.2,v x y k.2.2]
  bounded := by intro x;unfold paired bit;split <;> decide

theorem halfCouple (i l : Fin n) (g h : Vec n → Mask) (s : List (Fin n))
    (u : Local s g) (v : Local s h) (size : s.length+2 ≤ K) (ne : i ≠ l)
    (ai : i ∉ s) (al : l ∉ s) :
    halfCost (couple i l g h s u v size) := by
  intro p hp
  exact pairMass hp i l ne g h (fun x => insensitive u x i ai)
    (fun x => insensitive u x l al) (fun x => insensitive v x i ai)
    (fun x => insensitive v x l al)

theorem conflictMass {p : Law (Vec n)} {q : Law α} {raw : α → Vec n}
    (hp : Fair p) (law : Close p q raw K e) (cs : List (Charge n K 1))
    (valid : ∀ c ∈ cs, halfCost c) :
    cs.length*mass p ≤ 2*(q.M (fun a => total cs (raw a)) + cs.length*e) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.forall_mem_cons] at valid
    have a := valid.1 p hp
    have b := (integral law c.sites c.size c.cost c.locality _ c.bounded).1
    specialize ih valid.2
    simp only [total,List.map_cons,List.sum_cons,q.add,List.length_cons,Nat.succ_mul] at ih ⊢
    omega

theorem discarded {p : Law (Vec n)} {q : Law α} {raw v : α → Vec n} {seen : List (Fin n)}
    (g : Growth q K D R raw j seen v) (hp : Fair p) (hd : K+1 ≤ d)
    (law : Close p q raw (d*(K+1)^j) e) (small : 4*e ≤ mass p)
    (cs : List (Charge n d 1)) (valid : ∀ c ∈ cs, halfCost c)
    (inc : ∀ i ∈ seen, (cs.filter fun c => affected c i).length ≤ B) :
    cs.length*mass p ≤ 4*(q.M (fun a => total cs (v a)) + B*allowance n D R e j) := by
  obtain ⟨x,ed,close,sub,agree,h⟩ := closeAfter g hp hd law
  have a := conflictMass hp close cs valid
  have b := q.mono (fun i => total cs (x i)) (fun i => total cs (v i) + B*(ed i).length)
    (fun i => by
      have c := (allEdits cs _ _ _ (agree i)).1
      rw [Nat.one_mul] at c
      exact Nat.le_trans c (Nat.add_le_add_left (boundedEdits _ _ _ (fun k hk => inc k (sub i hk))) _))
  rw [q.add,leftScale] at b
  have c := Nat.mul_le_mul_left B h
  have z := Nat.mul_le_mul_left cs.length small
  rw [Nat.mul_left_comm cs.length 4] at z
  omega

end Sparse.Name
#print axioms Sparse.Name.halfCertain
#print axioms Sparse.Name.halfCouple
#print axioms Sparse.Name.conflictMass
#print axioms Sparse.Name.discarded
