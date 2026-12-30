import Groups
import Rounds

namespace Sparse.Groups
open Sparse.Affine
variable {α β γ : Type} {n : Nat}

structure Rule (n : Nat) (β : Type) where
  dst : Fin n
  src : List (Fin n)
  uses : β → Nat
  out : Vec n → (β → Bool) → Bool
  loc : ∀ z, Local src (fun x => out x z)
  agree : ∀ x z w, (∀ i, 0 < uses i → z i = w i) → out x z = out x w

def use (i : β) (r : Rule n β) := r.uses i

def fresh (xs : List (Rule n β)) :=
  (xs.map Rule.dst).Nodup ∧ ∀ i ∈ xs, ∀ j ∈ xs, i.dst ∉ j.src

def fits (xs : List (Rule n β)) (x : Vec n) (z : β → Bool) :=
  ∀ r ∈ xs, x r.dst = r.out x z

open scoped Classical
noncomputable def flag (h : Prop) := if h then 1 else 0

theorem oneCode (p : Law (Vec n)) (hp : Name.Fair p) (xs : List (Rule n β))
    (h : fresh xs) (z : β → Bool) :
    p.M (fun x => flag (fits xs x z)) * 2^xs.length = mass p := by
  induction xs with
  | nil =>
    have e : (fun x : Vec n => flag (fits ([] : List (Rule n β)) x z)) = fun _ => 1 := by
      funext x; simp [flag,fits]
    rw [e]; simp [mass]
  | cons r xs ih =>
    obtain ⟨nd,avoid⟩ := h
    rw [List.map_cons,List.nodup_cons] at nd
    have pass (x) (s) (hs : s ∈ r::xs) : s.out (toggle x r.dst) z = s.out x z :=
      insensitive (s.loc z) x r.dst (avoid _ (by simp) s hs)
    have tail (x) : fits xs (toggle x r.dst) z ↔ fits xs x z := by
      unfold fits
      apply forall_congr'
      intro s
      apply forall_congr'
      intro hs
      have e : s.dst ≠ r.dst := fun k => nd.1 (List.mem_map.mpr ⟨s,hs,k⟩)
      rw [pass x s (List.mem_cons_of_mem _ hs)]
      simp [toggle,e]
    let f := fun x => flag (fits (r::xs) x z)
    have split : (fun x => f x + f (toggle x r.dst)) = fun x => flag (fits xs x z) := by
      funext x
      have e (y) : fits (r::xs) y z ↔ y r.dst = r.out y z ∧ fits xs y z :=
        List.forall_mem_cons
      simp only [f,e,tail,pass x r (by simp),show toggle x r.dst r.dst = !(x r.dst) by simp [toggle]]
      by_cases k : fits xs x z <;> cases x r.dst <;> cases r.out x z <;> simp [flag,k]
    have w := congrArg p.M split
    rw [p.add,hp r.dst f] at w
    have t := ih ⟨nd.2,fun i hi j hj => avoid _ (List.mem_cons_of_mem _ hi)
      _ (List.mem_cons_of_mem _ hj)⟩
    rw [← w, Nat.add_mul] at t
    rw [List.length_cons,Nat.pow_succ,← Nat.mul_assoc]
    change p.M f * 2^xs.length * 2 = _
    omega

noncomputable def configs : List β → List (β → Bool)
  | [] => [fun _ => false]
  | i::s => (configs s).map (fun z j => if j = i then false else z j) ++
      (configs s).map (fun z j => if j = i then true else z j)

theorem configsSize (s : List β) : (configs s).length = 2^s.length := by
  induction s with
  | nil => rfl
  | cons i s ih => simp [configs,ih,Nat.pow_succ]; omega

theorem configsCover (s : List β) (z : β → Bool) :
    ∃ w ∈ configs s, ∀ j ∈ s, z j = w j := by
  induction s with
  | nil => exact ⟨_,List.mem_singleton_self _,by simp⟩
  | cons i s ih =>
    obtain ⟨w,hw,k⟩ := ih
    refine ⟨fun j => if j = i then z i else w j,?_,?_⟩
    · rw [configs,List.mem_append]
      cases z i
      · exact .inl (List.mem_map_of_mem hw)
      · exact .inr (List.mem_map_of_mem hw)
    · intro j hj
      by_cases e : j = i
      · simp [e]
      · simp [e,k j ((List.mem_cons.mp hj).resolve_left e)]

theorem sumLaw (p : Law α) (ys : List β) (f : β → α → Nat) :
    p.M (fun a => (ys.map fun y => f y a).sum) = (ys.map fun y => p.M (f y)).sum := by
  induction ys with
  | nil => simp [constM]
  | cons y ys ih => simp only [List.map_cons,List.sum_cons,p.add,ih]

theorem memberBound (l : List β) (f : β → Nat) (i : β) (h : i ∈ l) :
    f i ≤ (l.map f).sum := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem h
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons]; omega

def params (bs : List β) (xs : List (Rule n β)) :=
  bs.filter fun i => decide (0 < count use i xs)

theorem number (bs : List β) (xs : List (Rule n β)) :
    (params bs xs).length = charge use active bs xs := by
  unfold params charge
  induction bs with
  | nil => rfl
  | cons i bs ih =>
    by_cases k : 0 < count use i xs
    · rw [List.filter_cons_of_pos (by simpa using k),List.length_cons,ih,List.map_cons,List.sum_cons]
      simp [active,Nat.ne_of_gt k,Nat.add_comm]
    · rw [List.filter_cons_of_neg (by simpa using k),ih,List.map_cons,List.sum_cons]
      simp [active,Nat.eq_zero_of_not_pos k]

def Possible (xs : List (Rule n β)) (x : Vec n) := ∃ z, fits xs x z

theorem fewCodes (bs : List β) (all : ∀ i, i ∈ bs) (xs : List (Rule n β)) (x : Vec n) :
    flag (Possible xs x) ≤
     ((configs (params bs xs)).map (fun z => flag (fits xs x z))).sum := by
  by_cases h : Possible xs x
  · obtain ⟨z,hz⟩ := h
    obtain ⟨w,hw,e⟩ := configsCover (params bs xs) z
    have k : fits xs x w := by
      intro r hr
      rw [hz r hr]
      apply r.agree
      intro i hi
      have pos := Nat.lt_of_lt_of_le hi (memberBound xs (use i) r hr)
      exact e i (List.mem_filter.mpr ⟨all i,decide_eq_true pos⟩)
    exact Nat.le_trans (show flag (Possible xs x) ≤ flag (fits xs x w) by
      simp [flag,k]; split <;> omega) (memberBound _ (fun v => flag (fits xs x v)) w hw)
  · simp [flag,h]

theorem half (p : Law (Vec n)) (hp : Name.Fair p) (bs : List β) (all : ∀ i, i ∈ bs)
    (xs : List (Rule n β)) (h : fresh xs) (low : charge use active bs xs < xs.length) :
    2 * p.M (fun x => flag (Possible xs x)) ≤ mass p := by
  let t := params bs xs
  let f := fun z x => flag (fits xs x z)
  have bound := p.mono _ _ (fewCodes bs all xs)
  rw [sumLaw p (configs t) f] at bound
  have z (l : List (β → Bool)) : (l.map (fun w => p.M (f w))).sum * 2^xs.length =
      l.length * mass p := by
    induction l with
    | nil => simp
    | cons w l ih =>
      have u : p.M (f w) * 2^xs.length = mass p := oneCode p hp xs h w
      rw [List.map_cons,List.sum_cons,Nat.add_mul,u,ih,List.length_cons,Nat.succ_mul]
      omega
  have c := Nat.mul_le_mul_right (2^xs.length) bound
  rw [z,configsSize] at c
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n:=t.length))
  have u : t.length + 1 ≤ xs.length := by unfold t; rw [number];omega
  have v := Nat.mul_le_mul_left (p.M (fun x => flag (Possible xs x)))
    (Nat.pow_le_pow_right (by decide : 0 < 2) u)
  rw [Nat.pow_succ,Nat.mul_comm (2^t.length),← Nat.mul_assoc] at v
  rw [Nat.mul_comm (2^t.length)] at c
  rw [Nat.mul_comm 2]
  exact Nat.le_trans v c

end Sparse.Groups
#print axioms Sparse.Groups.oneCode
#print axioms Sparse.Groups.configsSize
#print axioms Sparse.Groups.configsCover
#print axioms Sparse.Groups.sumLaw
#print axioms Sparse.Groups.memberBound
#print axioms Sparse.Groups.number
#print axioms Sparse.Groups.fewCodes
#print axioms Sparse.Groups.half
