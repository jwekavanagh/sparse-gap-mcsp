import Routing

namespace Sparse.Stage
open Sparse.Cut Sparse.Elim
variable {ι α : Type}

/-- The mark names one distinguished target occurrence in an expression.
No restriction is imposed on further consumer occurrences of the same label. -/
structure Mark (ι α : Type) where
  item : α
  target : Option ι

def Valid (body : α → Expr ι) (r : Mark ι α) :=
  ∀ i, r.target = some i → Exposed i (body r.item)

def targets (rs : List (Mark ι α)) := rs.filterMap Mark.target

def unmarked (rs : List α) : List (Mark ι α) := rs.map fun a => ⟨a,none⟩

theorem emptyTags (body : α → Expr ι) (rs : List α) :
    (unmarked (ι:=ι) rs).map Mark.item = rs ∧ targets (unmarked (ι:=ι) rs) = [] ∧
      ∀ r ∈ unmarked (ι:=ι) rs, Valid body r := by
  induction rs with
  | nil => simp [unmarked,targets]
  | cons a rs ih =>
    change (Mark.mk a (none : Option ι) :: unmarked rs).map _ = _ ∧
      targets (Mark.mk a (none : Option ι) :: unmarked rs) = _ ∧ _
    rw [List.map_cons,ih.1]
    refine ⟨rfl,ih.2.1,?_⟩
    exact List.forall_mem_cons.mpr ⟨by simp [Valid],ih.2.2⟩

theorem markOne (body : α → Expr ι) (rs : List α) (i : ι)
    (h : ∃ a ∈ rs, Exposed i (body a)) :
    ∃ vs : List (Mark ι α), vs.map Mark.item = rs ∧ targets vs = [i] ∧
      ∀ r ∈ vs, Valid body r := by
  obtain ⟨a,m,k⟩ := h
  obtain ⟨l,t,rfl⟩ := List.append_of_mem m
  obtain ⟨p,q,z⟩ := emptyTags body l
  obtain ⟨b,c,d⟩ := emptyTags body t
  refine ⟨unmarked l ++ ⟨a,some i⟩ :: unmarked t,?_,?_,?_⟩
  · rw [List.map_append,List.map_cons,b,p]
  · unfold targets at q c ⊢
    rw [List.filterMap_append,q,List.nil_append]
    exact congrArg (List.cons i) c
  rw [List.forall_mem_append,List.forall_mem_cons]
  exact ⟨z,by simpa [Valid] using k,d⟩

abbrev Guard (ι : Type) := Mark ι (Expr ι)
abbrev Write (ι : Type) := Mark ι (ι × Expr ι)

def remove (p : ι → Bool) (s : List ι) := s.filter fun i => !(p i)

theorem deliver (p : ι → Bool) (r : Guard ι) (v : Valid id r) :
    ∃ gs : List (Guard ι), ∃ ws : List (Write ι),
      gs.map Mark.item = guards (separate p r.item) ∧
      ws.map Mark.item = writes (separate p r.item) ∧
      targets gs ++ targets ws = remove p (targets [r]) ∧
      (∀ g ∈ gs, Valid id g) ∧ (∀ w ∈ ws, Valid Prod.snd w) := by
  obtain ⟨a,b,k⟩ := emptyTags id (guards (separate p r.item))
  obtain ⟨d,e,u⟩ := emptyTags Prod.snd (writes (separate p r.item))
  by_cases z : remove p (targets [r]) = []
  · exact ⟨_,_,a,d,by rw [b,e,z];rfl,k,u⟩
  obtain ⟨i,t,h⟩ : ∃ i, r.target = some i ∧ p i = false := by
    cases w : r.target with
    | none => simp [remove,targets,w] at z
    | some i =>
      refine ⟨i,rfl,?_⟩
      cases f : p i with
      | false => rfl
      | true => simp [remove,targets,w,f] at z
  have m : remove p (targets [r]) = [i] := by simp [remove,targets,t,h]
  rcases route p i h r.item (v i t) with left|right
  · obtain ⟨gs,g0,g1,g2⟩ := markOne id _ i left
    exact ⟨gs,_,g0,d,by rw [g1,e,m];rfl,g2,u⟩
  obtain ⟨ws,w0,w1,w2⟩ := markOne Prod.snd _ i right
  exact ⟨_,ws,a,w0,by rw [b,w1,m];rfl,k,w2⟩

/-- Keep the origin of each block of auxiliary predictions. In
particular, a consumed private target leaves no mark in its block. -/
inductive Chunks (p : ι → Bool) : List (Guard ι) → List (Write ι) → Prop
  | nil : Chunks p [] []
  | cons {r : Guard ι} {rs : List (Guard ι)} {w ws : List (Write ι)} (eq : w.map Mark.item = writes (separate p r.item))
      (localMark : ∀ i, r.target = some i → p i = true → targets w = [])
      (tail : Chunks p rs ws) : Chunks p (r::rs) (w++ws)

theorem routed (p : ι → Bool) (rs : List (Guard ι)) (v : ∀ r ∈ rs, Valid id r) :
    ∃ gs : List (Guard ι), ∃ ws : List (Write ι),
      gs.map Mark.item = reduced p (rs.map Mark.item) ∧
      ws.map Mark.item = predictions p (rs.map Mark.item) ∧
      (targets gs ++ targets ws).Perm (remove p (targets rs)) ∧
      (∀ g ∈ gs, Valid id g) ∧ (∀ w ∈ ws, Valid Prod.snd w) ∧ Chunks p rs ws := by
  induction rs with
  | nil => exact ⟨[],[],rfl,rfl,List.Perm.nil,by simp,by simp,Chunks.nil⟩
  | cons r rs ih =>
    rw [List.forall_mem_cons] at v
    obtain ⟨g,w,a,b,c,d,e⟩ := deliver p r v.1
    obtain ⟨gs,ws,u,y,z,j,k,tail⟩ := ih v.2
    have block : Chunks p (r::rs) (w++ws) := by
      apply Chunks.cons b _ tail
      intro i hi he
      simp [remove,targets,hi,he] at c
      simpa [targets] using c.2
    refine ⟨g++gs,w++ws,?_,?_,?_,List.forall_mem_append.mpr ⟨d,j⟩,
      List.forall_mem_append.mpr ⟨e,k⟩,block⟩
    · rw [List.map_append,a,u,List.map_cons];rfl
    · rw [List.map_append,b,y,List.map_cons];rfl
    have add (s t : List ι) : remove p (s++t) = remove p s ++ remove p t := List.filter_append _ _
    have push {β : Type} (s t : List (Mark ι β)) : targets (s++t) = targets s ++ targets t :=
      List.filterMap_append
    rw [push,push,show r::rs = [r]++rs from rfl,push,add,← c]
    refine List.Perm.trans ?_ ((List.Perm.refl _).append z)
    simp only [List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc,← List.append_assoc (targets w)]
    exact List.Perm.append_right _ List.perm_append_comm

end Sparse.Stage
#print axioms Sparse.Stage.emptyTags
#print axioms Sparse.Stage.markOne
#print axioms Sparse.Stage.deliver
#print axioms Sparse.Stage.routed
