import SweepCost

namespace Sparse.Stage
open Sparse.Cut Sparse.Elim Sparse.Pack Sparse.Affine Sparse.Neighborhood Sparse.Assembly
variable {n m w d K M D e loss : Nat} {ι η α : Type}

theorem fromSweep {f : Law (Vec n)} {q : Law α} {raw : α → Vec n}
    (fair : Name.Fair f) (same : mass f = mass q) (pos : 0 < mass q)
    (law : Name.Close f q raw (radius K*K) e)
    (small : e * 2^(radius K*K+1) ≤ mass q)
    (t : Chain (Source m w)) {k b : Nat} (packed : Packed b t) (widthBound : 2*b+1 ≤ K)
    {pool rest : List (Label t)} {free : Label t → Prop}
    {gs hs : List (Guard (Label t))} {ws vs : List (Write (Label t))}
    (r : Run (variableSite t) (first t) (indexed t) gs ws d)
    (s : Sweep d k (remain (variableSite t) (first t)) pool gs free rest hs vs)
    (u : View (Label t) η n free)
    (two : ∀ i, u.ord i = true → bill (Stage.point u i) (gs.map Mark.item) ≤ 2)
    (v : α → Vec n) (z : α → η → Bool) (ed : α → List (Fin n))
    (source : ∀ i, ∃ x y a, Solves t (feed x y) a ∧ state u (v i) (z i) = env t x y a)
    (l : List (Fin m → Bool)) (cat : ∀ y, Accept (eval t) y → y ∈ l) (size : l.length ≤ 2^M)
    (agree : ∀ a i, i ∉ ed a → v a i = raw a i)
    (inc : ∀ a i, i ∈ ed a → bill (Stage.point u i) (gs.map Mark.item) ≤ D)
    (budget : (mass q*M + 2*(mass q*cap M d k) + D*q.M (fun a => (ed a).length)) *
      amplification K * K + mass q*cap M d k +
      2 * localError q ed (2*bill (Stage.hidden u) (hs.map Mark.item)+hs.length) K D e ≤ mass q * loss)
    (failures : (mass q*cap M d k + q.M (fun a => (ed a).length)*D) * 2^(K+1) ≤ mass q * loss) :
    6*((List.finRange n).filter u.ord).length + 12*Stage.charge (Stage.hidden u) hs ≤
      27*consumers id (Stage.hidden u) hs + 24*(hs.filter (lone u)).length + 6*M + 30*loss := by
  have cert (i : α) : Ensemble free hs
      (state u (v i) (z i)) M (cap M d k) (cap M d k) := by
    obtain ⟨x,y,a,h,k⟩ := source i
    rw [k]
    exact (certifySweep t r s x y a h l cat size).1
  let ps := fun i => Classical.choose (cert i)
  obtain ⟨valid,_,mon,limit⟩ := sweepShape s r.2.2.1
  have width : ∀ a ∈ hs.map Mark.item, (leaves a).length ≤ K := by
    have bnd : ∀ e ∈ gs.map Mark.item, area e ≤ 2*b := by
      rw [r.1,(indexValid t).1]
      exact reducedArea _ _ _ (packedArea t packed)
    intro a ha
    have h := limit _ bnd a ha
    have := areaLeaves a
    rw [countLeaves]
    omega
  have bound (i : Fin n) := mon (Stage.point u i)
  refine finalTests (P:=cap M d k) (E:=cap M d k) (D:=D) fair same pos law small
    u hs valid width (fun i hi => Nat.le_trans (bound i) (two i hi)) v z ps ed ?_ ?_ agree
    (fun a i hi => Nat.le_trans (bound i) (inc a i hi)) budget failures
  · intro i
    obtain ⟨j,_,len,c⟩ := Classical.choose_spec (cert i)
    exact ⟨j,len,c⟩
  · intro i
    obtain ⟨_,len,_⟩ := Classical.choose_spec (cert i)
    exact len


theorem prepare (t : Chain (Source m w)) (h : Packed K t) :
    ∃ gs ws, Run (variableSite t) (first t) (indexed t) gs ws (4*K+1) ∧
      ∀ (pool : List (Label t)) (b j : Nat),
        (∀ i ∈ pool, remain (variableSite t) (first t) i) →
        pool.length < b*(j+1) →
        ∃ n free rest hs vs, n < b ∧ waiting rest hs ≤ j ∧
          Sweep (4*K+1) n (remain (variableSite t) (first t)) pool gs free rest hs vs := by
  obtain ⟨gs,ws,r,_⟩ := twice t h
  refine ⟨gs,ws,r,?_⟩
  intro pool b j legal room
  have bnd : ∀ e ∈ gs.map Mark.item, area e ≤ 2*K := by
    rw [r.1,(indexValid t).1]
    exact reducedArea _ _ _ (packedArea t h)
  have z := chooseSweep b j _ _ _ legal r.2.2.1 bnd room
  rw [show 2*(2*K)+1 = 4*K+1 by omega] at z
  exact z

end Sparse.Stage
#print axioms Sparse.Stage.fromSweep
#print axioms Sparse.Stage.prepare
