import Pending

namespace Sparse.Select
open Sparse.Stage Sparse.Elim Sparse.Pack Sparse.Cut Sparse.Affine Sparse.Cascade
open scoped Classical
variable {n w K H B R rounds passes m limit : Nat} {α : Type}
    {q : Law α} {raw : α → Vec n} {y : α → Fin w → Bool}
    {t : Chain (Source n w)} {val : α → Wire t → Bool}
    (z : Layout.Frame t q H B R K raw y val m rounds limit passes)
variable (a : Allocation z) (d : Fin n)

theorem uniqueImage {β γ : Type} {f : β → γ} {l : List β} (h : (l.map f).Nodup)
    {x y : β} (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => contradiction
  | cons u l ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl|hx1 <;> rcases List.mem_cons.mp hy with rfl|hy
    · rfl
    · exact False.elim (h.1 (e.symm ▸ List.mem_map_of_mem hy))
    · exact False.elim (h.1 (e ▸ List.mem_map_of_mem hx1))
    exact ih h.2 hx1 hy

noncomputable def pick (i : Fin n) : Write (Label t) :=
  if h : ∃ v ∈ a.sel, dst d v = i then Classical.choose h
  else ⟨(Extract.raw t d,.con false),none⟩

theorem picked {i : Fin n} (h : i ∈ a.sel.map (dst d)) :
    pick z a d i ∈ a.sel ∧ dst d (pick z a d i) = i := by
  unfold pick
  split
  · rename_i e
    exact Classical.choose_spec e
  · rename_i e
    exact False.elim (e (List.mem_map.mp h))

theorem recovered (v : Write (Label t)) (h : v ∈ a.sel) : pick z a d (dst d v) = v := by
  obtain ⟨b,c⟩ := picked z a d (List.mem_map_of_mem h)
  exact uniqueImage (destinations z a d) (List.mem_append.mpr (.inl b))
    (List.mem_append.mpr (.inl h)) c

def markSite (d : Fin n) (s : Write (Label t) → List (Fin n)) (i : Fin n)
    (v : Write (Label t)) := bit (decide (i ∈ dst d v :: s v))

noncomputable def mismatch (g : Write (Label t) → Vec n → Name.Mask) (x : α)
    (v : Write (Label t)) :=
  let u := Layout.vector z.a raw y val x
  bit (u (dst d v) ^^ g v u (env t (raw x) (y x) (val x) (arg z v)))

structure Filling where
  sites : Write (Label t) → List (Fin n)
  mask : Write (Label t) → Vec n → Name.Mask
  width : ∀ v ∈ pending z a, (sites v).length ≤ H
  loc : ∀ v ∈ pending z a, Local (sites v) (mask v)
  fresh : ∀ v ∈ pending z a, ∀ w ∈ pending z a, dst d w ∉ sites v
  fixed : ∀ v ∈ pending z a, unpaid (rate z) v = [] → ∀ x b, mask v x b = mask v x false
  errors : q.M (fun x => Stage.sum (pending z a) (mismatch z d mask x)) ≤ R
  bound : ∀ i ∈ z.seen, Stage.sum (pending z a) (markSite d sites i) ≤ B

end Sparse.Select
#print axioms Sparse.Select.uniqueImage
#print axioms Sparse.Select.picked
#print axioms Sparse.Select.recovered
