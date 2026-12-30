import Prune
import Residual

namespace Sparse.Stage
open Sparse.Cut Sparse.Elim
variable {ι α β : Type} {M E d : Nat}

theorem flatter (f : α → List β) {s t : List α} (h : s.Sublist t) :
    (s.flatMap f).Sublist (t.flatMap f) := by
  induction h with
  | slnil => exact List.Sublist.refl _
  | cons i h ih =>
    rw [List.flatMap_cons]
    exact ih.trans (List.sublist_append_right _ _)
  | cons_cons i h ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (List.Sublist.refl _).append ih

theorem omissions (f : α → List β) {s t : List α} (h : s.Sublist t)
    (cap : ∀ i ∈ t, (f i).length ≤ d) :
    (t.flatMap f).length + s.length*d ≤ (s.flatMap f).length + t.length*d := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons i h ih =>
    rw [List.forall_mem_cons] at cap
    have k := ih cap.2
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega
  | cons_cons i h ih =>
    have k := ih (List.forall_mem_cons.mp cap).2
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul];omega

theorem discardBound {x : ι → Bool} {free : ι → Prop} {es : List (Expr ι)}
    {l : List (ι → Bool)} (f : Fiber x free es l) (p q : ι → Bool)
    (policy : ∀ i, p i = true → q i = false → free i)
    (prior : List ι) (budget : ∀ i, p i = true → q i = true → i ∈ prior)
    (n : ((predictions p es).map Prod.fst).Nodup)
    (M d : Nat) (small : l.length ≤ 2^M)
    (width : ∀ e ∈ es, (leaves e).length ≤ d) :
    es.length ≤ (retain p x (kept p q es)).length + prior.length + M := by
  have c := cleanKeys p q es n free policy
  obtain ⟨a,b,_,_⟩ := untouched (unchangedTrees p q es) x
  have nd := c.1
  rw [← a] at nd
  have u := (losses (dropChecks f p q) _ c.2 nd M d small
    (fun e he => width e (List.mem_filter.mp he).1)).1
  rw [b] at u
  have z := hitCount p q es prior budget n
  have v : (es.filter (affected p q)).length + (kept p q es).length = es.length :=
    Sparse.partition _ _
  have w : (protect p x (kept p q es)).length + (retain p x (kept p q es)).length =
    (kept p q es).length := Sparse.partition _ _
  omega

/-- The syntax is fixed. The certified sublist may depend on the sample.
On unchanged coordinates outside the remaining free set the lifted assignment
is required to agree with the original sample. -/
def Certified (x : ι → Bool) (can : ι → Prop) (pins : List ι) (es : List (Expr ι))
    (l : List (ι → Bool)) (E : Nat) :=
  ∃ ts : List (Expr ι), ts.Sublist es ∧ es.length ≤ ts.length+E ∧
    Fiber x (fun i => can i ∧ i ∉ pins) ts l

def LocalSize (p : ι → Bool) (es : List (Expr ι)) (d : Nat) :=
  ∀ e ∈ es, (leaves e).length ≤ d ∧ (guards (separate p e)).length ≤ d ∧
    (writes (separate p e)).length ≤ d

def wrong (x : ι → Bool) (z : ι × Expr ι) := x z.1 != ev x z.2

theorem failures (x : ι → Bool) (s t : List (ι × Expr ι)) (h : s.Sublist t)
    (good : follows x x s) : (t.filter (wrong x)).length + s.length ≤ t.length := by
  have sub := h.filter (fun z => !(wrong x z))
  have k : s.filter (fun z => !(wrong x z)) = s :=
    List.filter_eq_self.mpr (fun z hz => by simp [wrong,good z hz])
  rw [k] at sub
  have c := sub.length_le
  have a := Sparse.partition t (wrong x)
  omega

theorem pass {x : ι → Bool} {can : ι → Prop} {es : List (Expr ι)} {prior : List ι}
    {l : List (ι → Bool)} (f : Certified x can prior es l E) (p : ι → Bool)
    (policy : ∀ i, p i = true → can i)
    (n : ((predictions p es).map Prod.fst).Nodup)
    (small : l.length ≤ 2^M) (width : LocalSize p es d) :
    ∃ more : List ι, more.length ≤ (prior.length+M)*d ∧
      Certified x (fun i => can i ∧ p i = false) (prior ++ more)
        (reduced p es) l ((E+prior.length+M)*d) ∧
      ((predictions p es).filter (wrong x)).length ≤ (E+prior.length+M)*d := by
  classical
  obtain ⟨ts,sub,k,u⟩ := f
  let q := fun i => decide (i ∈ prior)
  have po : ∀ i, p i = true → q i = false → can i ∧ i ∉ prior :=
    fun i hi h => ⟨policy i hi,of_decide_eq_false h⟩
  have bu : ∀ i, p i = true → q i = true → i ∈ prior :=
    fun _ _ h => of_decide_eq_true h
  have nd : ((predictions p ts).map Prod.fst).Nodup :=
    n.sublist ((flatter (fun e => writes (separate p e)) sub).map _)
  have w (e) (he : e ∈ ts) := (width e (sub.subset he)).1
  obtain ⟨more,m,b⟩ := pruned u p q po prior bu nd M d small w
  let ys := retain p x (kept p q ts)
  have ysSub : ys.Sublist es :=
    List.filter_sublist.trans (List.filter_sublist.trans sub)
  have len : es.length*d ≤ ys.length*d + (E+prior.length+M)*d := by
    rw [← Nat.add_mul]
    have a : ts.length ≤ ys.length + prior.length + M := discardBound u p q po prior bu nd M d small w
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨more,m,⟨reduced p ys,flatter _ ysSub,?_,?_⟩,?_⟩
  · have h : (reduced p es).length + ys.length*d ≤ (reduced p ys).length + es.length*d :=
      omissions _ ysSub (fun e he => (width e he).2.1)
    omega
  · have r : (fun i => (can i ∧ p i = false) ∧ i ∉ prior ++ more) =
        (fun i => (can i ∧ i ∉ prior) ∧ p i = false ∧ i ∉ more) := by
      funext i
      simp only [List.mem_append,not_or]
      exact propext ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,
        fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩
    rw [r]
    exact b
  · have h : (predictions p es).length + ys.length*d ≤
        (predictions p ys).length + es.length*d :=
      omissions _ ysSub (fun e he => (width e he).2.2)
    have good := (sample p x _ (dropChecks u p q).sat).2
    have a := failures x (predictions p ys) (predictions p es) (flatter _ ysSub) good
    omega

end Sparse.Stage
#print axioms Sparse.Stage.flatter
#print axioms Sparse.Stage.omissions
#print axioms Sparse.Stage.discardBound
#print axioms Sparse.Stage.failures
#print axioms Sparse.Stage.pass
