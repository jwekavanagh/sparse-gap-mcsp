import Stage

namespace Sparse.Stage
open Sparse.Cut Sparse.Elim Sparse.Affine
variable {n M E : Nat} {ι η : Type}

/-- The vector may include unused coordinates and visible sites. Only
ordinary sites need representatives, and all their preimages must be free. -/
structure View (ι η : Type) (n : Nat) (can : ι → Prop) where
  ord : Fin n → Bool
  label : ι → Fin n ⊕ η
  repr : Fin n → ι
  right : ∀ i, ord i = true → label (repr i) = .inl i
  legal : ∀ j i, label j = .inl i → ord i = true → can j

variable {can : ι → Prop}

def state (u : View ι η n can) (x : Vec n) (z : η → Bool) :=
  fun j => Sum.elim x z (u.label j)

def relabel (u : View ι η n can) (es : List (Expr ι)) :=
  es.map (Pack.sub (fun j => .lit (u.label j)))

def pinned (u : View ι η n can) (ps : List ι) :=
  ps.filterMap fun j => (u.label j).getLeft?

theorem pinBound (u : View ι η n can) (ps : List ι) :
    (pinned u ps).length ≤ ps.length := List.length_filterMap_le _ _

theorem inPins (u : View ι η n can) (ps : List ι) (j : ι) (h : j ∈ ps)
    (i : Fin n) (m : u.label j = .inl i) : i ∈ pinned u ps :=
  List.mem_filterMap.mpr ⟨j,h,by simp [m]⟩

theorem satCount (x : ι → Bool) (s t : List (Expr ι)) (h : s.Sublist t)
    (good : ok x s) : (t.filter (fun e => !ev x e)).length + s.length ≤ t.length := by
  have sub := h.filter (fun e => !!ev x e)
  have k : s.filter (fun e => !!ev x e) = s :=
    List.filter_eq_self.mpr (fun z hz => by simp [good z hz])
  rw [k] at sub
  have c := sub.length_le
  have a := Sparse.partition t (fun e => !ev x e)
  omega

theorem errorBound (u : View ι η n can) (x : Vec n) (z : η → Bool) (ps : List ι)
    (es : List (Expr ι)) (l : List (ι → Bool))
    (h : Certified (state u x z) can ps es l E) :
    Split.misses (relabel u es) x z ≤ E := by
  obtain ⟨s,sub,sz,f⟩ := h
  have k := satCount _ _ _ sub f.sat
  rw [Split.misses,relabel,List.filter_map,List.length_map]
  have e : ((fun a => !ev (Sum.elim x z) a) ∘
      Pack.sub (fun j => Expr.lit (u.label j))) = fun a => !ev (state u x z) a := by
    funext a
    simp only [Function.comp_apply,Pack.subEv,ev];rfl
  rw [e]
  omega

def projected (u : View ι η n can) (x : Vec n) (ps : List ι) (w : ι → Bool) : Vec n :=
  fun i => if u.ord i && !(decide (i ∈ pinned u ps)) then w (u.repr i) else x i

theorem limited (u : View ι η n can) (x : Vec n) (z : η → Bool) (ps : List ι)
    (es : List (Expr ι)) (l : List (ι → Bool))
    (h : Certified (state u x z) can ps es l E) (small : l.length ≤ 2^M) :
    Split.Limited (relabel u es) u.ord x z (pinned u ps) M := by
  obtain ⟨s,sub,_,f⟩ := h
  refine ⟨l.map (projected u x ps),by simpa,?_⟩
  intro y fix keep
  have sat : ok (state u y z) s := by
    intro e he
    have k := keep _ (List.mem_map_of_mem (f:=Pack.sub (fun j => Expr.lit (u.label j))) (sub.subset he))
    simp only [Pack.subEv,ev] at k
    exact k.trans (f.sat e he)
  have same (j) (out : ¬ (can j ∧ j ∉ ps)) : state u y z j = state u x z j := by
    unfold state
    cases k : u.label j with
    | inr => rfl
    | inl i =>
      apply fix
      cases a : u.ord i with
      | false => exact .inl rfl
      | true =>
        have m := u.legal j i k a
        exact .inr (inPins u ps j (Classical.byContradiction (fun p => out ⟨m,p⟩)) i k)
  obtain ⟨w,hw,g⟩ := f.cover _ sat same
  refine List.mem_map.mpr ⟨w,hw,?_⟩
  funext i
  unfold projected
  cases k : u.ord i with
  | false => simp [fix i (.inl k)]
  | true =>
    by_cases a : i ∈ pinned u ps
    · simp [a,fix i (.inr a)]
    have r := u.right i k
    have t := g (u.repr i) ⟨u.legal _ _ r k,fun m => a (inPins u ps _ m i r)⟩
    simpa [state,r,a] using t.symm

end Sparse.Stage
#print axioms Sparse.Stage.pinBound
#print axioms Sparse.Stage.inPins
#print axioms Sparse.Stage.satCount
#print axioms Sparse.Stage.errorBound
#print axioms Sparse.Stage.limited
