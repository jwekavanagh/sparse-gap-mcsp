import Sweep

namespace Sparse.Stage
open Sparse.Cut Sparse.Pack Sparse.Elim
variable {ι : Type} {d k M P E : Nat} {gs hs : List (Guard ι)} {vs : List (Write ι)}
    {can free : ι → Prop} {pool rest : List ι}

theorem sweepShape (s : Sweep d k can pool gs free rest hs vs)
    (valid : ∀ g ∈ gs, Valid id g) :
    (∀ g ∈ hs, Valid id g) ∧ (∀ z ∈ vs, Valid Prod.snd z) ∧
    (∀ u, bill u (hs.map Mark.item) ≤ bill u (gs.map Mark.item)) ∧
    (∀ a, (∀ e ∈ gs.map Mark.item, area e ≤ a) → ∀ e ∈ hs.map Mark.item, area e ≤ a) := by
  induction s with
  | stop => exact ⟨valid,by simp,fun _ => Nat.le_refl _,fun _ h => h⟩
  | @step can pool gs next ws n free rest hs vs r _ ih =>
    obtain ⟨v,w,h,b⟩ := ih r.2.2.1
    refine ⟨v,List.forall_mem_append.mpr ⟨r.2.2.2.1,w⟩,fun u => Nat.le_trans (h u) ?_,
      fun a cap => b a ?_⟩
    · rw [r.1]
      exact noGrowth _ _ _
    · rw [r.1]
      exact reducedArea _ _ _ cap

def mistakes (x : ι → Bool) (ws : List (Write ι)) :=
  ((ws.map Mark.item).filter (wrong x)).length

theorem sweepCost (s : Sweep d k can pool gs free rest hs vs)
    (x : ι → Bool) (start : Ensemble can gs x M P E) :
    ∃ p e, Ensemble free hs x M p e ∧
      M+p+e+mistakes x vs ≤ (M+P+E)*(1+3*d)^k := by
  induction s generalizing P E with
  | stop =>
    refine ⟨P,E,start,?_⟩
    simp [mistakes]
  | @step can pool gs next ws n free rest hs vs r _ ih =>
    obtain ⟨u,v⟩ := r.2.2.2.2.2.2.2 x M P E start
    obtain ⟨p,e,a,b⟩ := ih u
    refine ⟨p,e,a,?_⟩
    change mistakes x ws ≤ _ at v
    have add : mistakes x (ws++vs) = mistakes x ws + mistakes x vs := by
      simp [mistakes,List.filter_append]
    have first : M+(P+(P+M)*d)+(E+P+M)*d + mistakes x ws ≤ (M+P+E)*(1+3*d) := by
      have t := Nat.mul_le_mul_right d (show P+M ≤ E+P+M by omega)
      rw [Nat.mul_add (M+P+E) 1,Nat.mul_one,← Nat.mul_assoc (M+P+E) 3,
        Nat.mul_comm (M+P+E) 3,Nat.mul_assoc 3,show M+P+E = E+P+M by omega]
      omega
    have m := Nat.mul_le_mul_right ((1+3*d)^n) first
    have c := Nat.mul_le_mul_left (mistakes x ws) (show 1 ≤ (1+3*d)^n from
      Nat.pow_pos (by omega))
    rw [Nat.mul_one] at c
    rw [Nat.add_mul] at m
    rw [add,Nat.pow_succ,Nat.mul_comm ((1+3*d)^n),← Nat.mul_assoc (M+P+E)]
    omega

theorem raiseLimits {x : ι → Bool} {t : Nat} (f : Ensemble can gs x M P E)
    (a : P ≤ t) (b : E ≤ t) : Ensemble can gs x M t t := by
  obtain ⟨ps,l,u,v,ts,sub,c,k⟩ := f
  exact ⟨ps,l,Nat.le_trans u a,v,ts,sub,Nat.le_trans c (Nat.add_le_add_left b _),k⟩

def cap (M d k : Nat) := (M+M*d+M*d)*(1+3*d)^k

theorem certifySweep {m w : Nat} (t : Chain (Source m w))
    {gs hs : List (Guard (Label t))} {ws vs : List (Write (Label t))}
    {pool rest : List (Label t)} {free : Label t → Prop}
    (r : Run (variableSite t) (first t) (indexed t) gs ws d)
    (s : Sweep d k (remain (variableSite t) (first t)) pool gs free rest hs vs)
    (x : Fin m → Bool) (z : Fin w → Bool) (a : Wire t → Bool)
    (sol : Solves t (feed x z) a) (l : List (Fin m → Bool))
    (cat : ∀ y, Accept (eval t) y → y ∈ l) (small : l.length ≤ 2^M) :
    Ensemble free hs (env t x z a) M (cap M d k) (cap M d k) ∧
    mistakes (env t x z a) ws ≤ M*d ∧ mistakes (env t x z a) vs ≤ cap M d k := by
  have start : Ensemble (variableSite t) (indexed t) (env t x z a) M 0 0 :=
    ⟨[],catalogFor t z l,Nat.le_refl _,by simpa [catalogFor] using small,seed t x z a sol l cat⟩
  obtain ⟨u,b⟩ := r.2.2.2.2.2.2.2 _ _ _ _ start
  simp only [Nat.zero_add] at b u
  obtain ⟨i,j,h,y⟩ := sweepCost s _ u
  refine ⟨raiseLimits h ?_ ?_,b,?_⟩ <;> unfold cap <;> omega

end Sparse.Stage
#print axioms Sparse.Stage.sweepShape
#print axioms Sparse.Stage.sweepCost
#print axioms Sparse.Stage.raiseLimits
#print axioms Sparse.Stage.certifySweep
