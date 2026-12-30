import Fiber

namespace Sparse.Cut
open Sparse.Elim Sparse.Pack
variable {ι : Type}

def equate (i : ι) (a : Expr ι) := Expr.inv (.xor a (.lit i))

theorem equalAt (i : ι) (a : Expr ι) (v : ι → Bool) :
    ev v (equate i a) = true ↔ ev v a = v i := by
  simp [equate,ev]

variable [DecidableEq ι]

def point (i : ι) (j : ι) : Nat := if j = i then 1 else 0
def plug (i : ι) (a : Expr ι) (j : ι) : Expr ι := if j = i then a else .lit j

def inlineAt (i : ι) (a : Expr ι) (es : List (Expr ι)) :=
  es.map (sub (plug i a))

def put (i : ι) (a : Expr ι) (v : ι → Bool) (j : ι) := ev v (plug i a j)

theorem putHere (i : ι) (a : Expr ι) (v : ι → Bool) :
    put i a v i = ev v a := by simp [put,plug]

theorem putAway (i j : ι) (a : Expr ι) (v : ι → Bool) (h : j ≠ i) :
    put i a v j = v j := by simp [put,plug,h,ev]

theorem inlined (i : ι) (a : Expr ι) (v : ι → Bool) (es : List (Expr ι)) :
    ok v (inlineAt i a es) ↔ ok (put i a v) es := by
  simp only [ok,inlineAt,List.forall_mem_map,subEv]
  rfl

theorem selfFree (i : ι) (a : Expr ι) (v : ι → Bool)
    (noLoop : weight (point i) a = 0) :
    ev (put i a v) a = put i a v i := by
  rw [putHere]
  apply weightAgree a _ _ _ noLoop
  intro j h
  exact putAway i j a v (by intro e; simp [point,e] at h)

theorem substitute {x : ι → Bool} {free : ι → Prop} {es : List (Expr ι)}
    {l : List (ι → Bool)} (i : ι) (a : Expr ι)
    (f : Fiber x free (equate i a :: es) l)
    (can : free i) (noLoop : weight (point i) a = 0) :
    Fiber x (fun j => free j ∧ j ≠ i) (inlineAt i a es) l := by
  have s := (cons _ _ _).mp f.sat
  constructor
  · have e : put i a x = x := by
      funext j
      by_cases k : j = i
      · subst j; rw [putHere]; exact (equalAt _ _ _).mp s.1
      · exact putAway _ _ _ _ k
    rw [inlined,e]
    exact s.2
  · intro v hv fix
    have h : ok (put i a v) (equate i a :: es) :=
      (cons _ _ _).mpr ⟨(equalAt _ _ _).mpr (selfFree i a v noLoop),(inlined _ _ _ _).mp hv⟩
    have k : ∀ j, ¬free j → put i a v j = x j := by
      intro j hj
      have ne : j ≠ i := by intro d; subst j; exact hj can
      rw [putAway _ _ _ _ ne]
      exact fix j (fun h => hj h.1)
    obtain ⟨z,hz,g⟩ := f.cover _ h k
    exact ⟨z,hz,fun j hj => (putAway i j a v hj.2).symm.trans (g _ hj.1)⟩

theorem billInline (i : ι) (a : Expr ι) (es : List (Expr ι)) (w : ι → Nat) :
    bill w (inlineAt i a es) = bill (fun j => if j = i then 0 else w j) es +
      bill (point i) es * weight w a := by
  have h : (fun j => weight w (plug i a j)) =
      fun j => (if j = i then 0 else w j) + point i j * weight w a := by
    funext j
    by_cases e : j = i <;> simp [plug,e,point,weight]
  unfold bill inlineAt
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,subWeight,h,weightAdd,weightMul,Nat.add_mul,ih]
    omega

def gates (es : List (Expr ι)) := (es.map area).sum

theorem gatesInline (i : ι) (a : Expr ι) (es : List (Expr ι)) :
    gates (inlineAt i a es) = gates es + bill (point i) es * area a := by
  have h : (fun j => area (plug i a j)) = fun j => point i j * area a := by
    funext j
    by_cases e : j = i <;> simp [plug,e,point,area]
  unfold gates inlineAt bill
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,subArea,h,weightMul,Nat.add_mul,ih]
    omega

theorem soleUse (i : ι) (a : Expr ι) (es : List (Expr ι))
    (one : bill (point i) es = 1) (w : ι → Nat) (other : w i = 0) :
    bill w (inlineAt i a es) = bill w (equate i a :: es) ∧
    gates (inlineAt i a es) + 1 = gates (equate i a :: es) := by
  have h : (fun j => if j = i then 0 else w j) = w := by
    funext j; by_cases e : j = i <;> simp [e,other]
  rw [billInline,gatesInline,one,h]
  simp only [bill,gates,equate,weight,area,List.map_cons,List.sum_cons,other,Nat.one_mul]
  omega

/-- A pinned name remains fixed. Its defining demand, when present,
still constrains the inputs below it. -/
theorem overridePinned {x : ι → Bool} {free : ι → Prop} {es : List (Expr ι)}
    {l : List (ι → Bool)} (i : ι) (f : Fiber x free es l) (pin : ¬free i) :
    Fiber x free (inlineAt i (.con (x i)) es) l := by
  have unchanged (v : ι → Bool) (h : v i = x i) : put i (.con (x i)) v = v := by
    funext j
    by_cases k : j = i
    · subst j; rw [putHere,ev,h]
    · exact putAway _ _ _ _ k
  constructor
  · rw [inlined,unchanged x rfl]
    exact f.sat
  · intro v hv fix
    rw [inlined,unchanged v (fix i pin)] at hv
    exact f.cover _ hv fix

theorem constantCost (i : ι) (b : Bool) (es : List (Expr ι))
    (w : ι → Nat) (other : w i = 0) :
    bill w (inlineAt i (.con b) es) = bill w es ∧
    gates (inlineAt i (.con b) es) = gates es := by
  have h : (fun j => if j = i then 0 else w j) = w := by
    funext j; by_cases e : j = i <;> simp [e,other]
  simp [billInline,gatesInline,h,weight,area]

end Sparse.Cut
#print axioms Sparse.Cut.equalAt
#print axioms Sparse.Cut.putHere
#print axioms Sparse.Cut.putAway
#print axioms Sparse.Cut.inlined
#print axioms Sparse.Cut.selfFree
#print axioms Sparse.Cut.substitute
#print axioms Sparse.Cut.billInline
#print axioms Sparse.Cut.gatesInline
#print axioms Sparse.Cut.soleUse
#print axioms Sparse.Cut.overridePinned
#print axioms Sparse.Cut.constantCost
