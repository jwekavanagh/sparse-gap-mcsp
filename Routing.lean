import Target

namespace Sparse.Stage
open Sparse.Cut Sparse.Elim
variable {ι : Type}

def Exposed (i : ι) (t : Expr ι) := ∃ r, Peel i t r

def Open (i : ι) : Active ι → Prop
  | .single => False
  | .inv a => Open i a
  | .phase a b => Open i a ∨ Exposed i b
  | .parity a b => Open i a ∨ Open i b
  | .pass _ _ | .meet _ _ => False

def InPiece (i : ι) : Piece ι → Prop
  | .plain a => Exposed i a
  | .priv a _ => Open i a

theorem splitOpen {i : ι} (p : ι → Bool) (ext : p i = false) {t r : Expr ι}
    (h : Peel i t r) : InPiece i (separate p t) := by
  induction h with
  | here => rw [separate,ite_eq_right (by simp [ext])];exact ⟨_,Peel.here⟩
  | @neg a r h ih =>
    rw [separate]
    cases e : separate p a with
    | plain b =>
      rw [e] at ih
      obtain ⟨_,v⟩ := ih
      exact ⟨_,Peel.neg v⟩
    | priv b d => rw [e] at ih;exact ih
  | @left a r b h ih =>
    rw [separate]
    cases e : separate p a with
    | plain t =>
      rw [e] at ih
      obtain ⟨_,v⟩ := ih
      cases separate p b with
      | plain s => exact ⟨_,Peel.left s v⟩
      | priv s d => exact Or.inr ⟨_,v⟩
    | priv t k =>
      rw [e] at ih
      cases separate p b <;> exact Or.inl ih
  | @right a r b h ih =>
    rw [separate]
    cases e : separate p a with
    | plain t =>
      rw [e] at ih
      obtain ⟨_,v⟩ := ih
      cases separate p b with
      | plain s => exact ⟨_,Peel.right s v⟩
      | priv s d => exact Or.inr ⟨_,v⟩
    | priv t k =>
      rw [e] at ih
      cases separate p b with
      | plain => exact Or.inl ih
      | priv => exact Or.inr ih

def InTests (i : ι) (es : List (Expr ι)) := ∃ t ∈ es, Exposed i t
def InWrites (i : ι) (ws : List (ι × Expr ι)) := ∃ w ∈ ws, Exposed i w.2

theorem partLeft (i : ι) (a b : List (Expr ι)) (u v : List (ι × Expr ι))
    (h : InTests i a ∨ InWrites i u) : InTests i (a++b) ∨ InWrites i (u++v) := by
  rcases h with ⟨t,m,k⟩|⟨t,m,k⟩
  · exact Or.inl ⟨t,List.mem_append.mpr (.inl m),k⟩
  exact Or.inr ⟨t,List.mem_append.mpr (.inl m),k⟩

theorem partRight (i : ι) (a b : List (Expr ι)) (u v : List (ι × Expr ι))
    (h : InTests i b ∨ InWrites i v) : InTests i (a++b) ∨ InWrites i (u++v) := by
  rcases h with ⟨t,m,k⟩|⟨t,m,k⟩
  · exact Or.inl ⟨t,List.mem_append.mpr (.inr m),k⟩
  exact Or.inr ⟨t,List.mem_append.mpr (.inr m),k⟩

theorem passes (i : ι) (a : Active ι) (d : Data ι a) (t : Expr ι)
    (h : Open i a ∨ Exposed i t) :
    InTests i (tests a t) ∨ InWrites i (pairs a d (solve a t)) := by
  induction a generalizing t with
  | single =>
    exact Or.inr ⟨(d,t),by simp [pairs,solve],h.resolve_left (fun e => e)⟩
  | inv a ih =>
    apply ih
    rcases h with k|⟨_,k⟩
    · exact Or.inl k
    exact Or.inr ⟨_,Peel.neg k⟩
  | phase a b ih =>
    apply ih
    rcases h with k|⟨_,k⟩
    · rcases k with u|⟨_,u⟩
      · exact Or.inl u
      exact Or.inr ⟨_,Peel.right t u⟩
    exact Or.inr ⟨_,Peel.left b k⟩
  | pass a b ih =>
    have k := h.resolve_left (fun e => e)
    rcases ih d t (.inr k) with ⟨s,m,u⟩|v
    · exact Or.inl ⟨s,List.mem_cons_of_mem _ m,u⟩
    exact Or.inr v
  | meet a b =>
    exact Or.inl ⟨t,by simp [tests],h.resolve_left (fun e => e)⟩
  | parity a b ih il =>
    simp only [tests,solve,pairs]
    rcases h with k|k
    · rcases k with u|u
      · exact partLeft _ _ _ _ _ (ih _ _ (.inl u))
      exact partRight _ _ _ _ _ (il _ _ (.inl u))
    exact partRight _ _ _ _ _ (il _ _ (.inr k))

theorem route (p : ι → Bool) (i : ι) (ext : p i = false) (t : Expr ι)
    (h : Exposed i t) : InTests i (guards (separate p t)) ∨ InWrites i (writes (separate p t)) := by
  obtain ⟨r,w⟩ := h
  have k := splitOpen p ext w
  cases e : separate p t with
  | plain a => rw [e] at k;exact Or.inl ⟨a,by simp [guards],k⟩
  | priv a d => rw [e] at k;exact passes i a d (.con true) (.inl k)

end Sparse.Stage
#print axioms Sparse.Stage.splitOpen
#print axioms Sparse.Stage.partLeft
#print axioms Sparse.Stage.partRight
#print axioms Sparse.Stage.passes
#print axioms Sparse.Stage.route
