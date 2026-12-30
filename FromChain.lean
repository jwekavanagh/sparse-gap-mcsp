import Run

namespace Sparse.Stage
open Sparse.Cut Sparse.Elim Sparse.Pack Sparse.Affine Sparse.Neighborhood Sparse.Assembly
variable {n m w d K M D e loss : Nat} {ι η α : Type}

theorem noGrowth (p : ι → Bool) (es : List (Expr ι)) (u : ι → Nat) :
    bill u (reduced p es) ≤ bill u es := by
  have h := (accounting p es u).2
  have h' : bill (fun i => if p i then 0 else u i) es ≤ bill u es := by
    clear h
    induction es with
    | nil => exact Nat.le_refl _
    | cons t ts ih =>
      unfold Cut.bill at *
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (weightMono _ (by intro i; split <;> omega)) ih
  omega

def pinLimit (M d : Nat) := M*d + (M*d+M)*d
def failLimit (M d : Nat) := (M*d+M*d+M)*d

theorem sampleRun (t : Chain (Source m w)) (p : Label t → Bool)
    {gs hs : List (Guard (Label t))} {ws vs : List (Write (Label t))}
    (r : Run (variableSite t) (first t) (indexed t) gs ws d)
    (s : Run (remain (variableSite t) (first t)) p gs hs vs d)
    (x : Fin m → Bool) (z : Fin w → Bool) (a : Wire t → Bool)
    (sol : Solves t (feed x z) a) (l : List (Fin m → Bool))
    (cat : ∀ y, Accept (eval t) y → y ∈ l) (small : l.length ≤ 2^M) :
    Ensemble (remain (remain (variableSite t) (first t)) p) hs (env t x z a) M
      (pinLimit M d) (failLimit M d) ∧
    ((ws.map Mark.item).filter (wrong (env t x z a))).length ≤ M*d ∧
    ((vs.map Mark.item).filter (wrong (env t x z a))).length ≤ failLimit M d := by
  have start : Ensemble (variableSite t) (indexed t) (env t x z a) M 0 0 :=
    ⟨[],catalogFor t z l,Nat.le_refl _,by simpa [catalogFor] using small,seed t x z a sol l cat⟩
  obtain ⟨u,b⟩ := r.2.2.2.2.2.2.2 _ _ _ _ start
  simp only [Nat.zero_add] at b u
  obtain ⟨v,c⟩ := s.2.2.2.2.2.2.2 _ _ _ _ u
  exact ⟨v,b,c⟩

theorem fromChain {f : Law (Vec n)} {q : Law α} {raw : α → Vec n}
    (fair : Name.Fair f) (same : mass f = mass q) (pos : 0 < mass q)
    (law : Name.Close f q raw (radius K*K) e)
    (small : e * 2^(radius K*K+1) ≤ mass q)
    (t : Chain (Source m w)) (p : Label t → Bool)
    {gs hs : List (Guard (Label t))} {ws vs : List (Write (Label t))}
    (r : Run (variableSite t) (first t) (indexed t) gs ws d)
    (s : Run (remain (variableSite t) (first t)) p gs hs vs d)
    (width : ∀ a ∈ hs.map Mark.item, (leaves a).length ≤ K)
    (u : View (Label t) η n (remain (remain (variableSite t) (first t)) p))
    (two : ∀ i, u.ord i = true → bill (Stage.point u i) (gs.map Mark.item) ≤ 2)
    (v : α → Vec n) (z : α → η → Bool) (ed : α → List (Fin n))
    (source : ∀ i, ∃ x y a, Solves t (feed x y) a ∧ state u (v i) (z i) = env t x y a)
    (l : List (Fin m → Bool)) (cat : ∀ y, Accept (eval t) y → y ∈ l) (size : l.length ≤ 2^M)
    (agree : ∀ a i, i ∉ ed a → v a i = raw a i)
    (inc : ∀ a i, i ∈ ed a → bill (Stage.point u i) (gs.map Mark.item) ≤ D)
    (budget : (mass q*M + 2*(mass q*pinLimit M d) + D*q.M (fun a => (ed a).length)) *
      amplification K * K + mass q*pinLimit M d +
      2 * localError q ed (2*bill (Stage.hidden u) (hs.map Mark.item)+hs.length) K D e ≤ mass q * loss)
    (failures : (mass q*failLimit M d + q.M (fun a => (ed a).length)*D) * 2^(K+1) ≤ mass q * loss) :
    6*((List.finRange n).filter u.ord).length + 12*Stage.charge (Stage.hidden u) hs ≤
      27*consumers id (Stage.hidden u) hs + 24*(hs.filter (lone u)).length + 6*M + 30*loss := by
  have cert (i : α) : Ensemble (remain (remain (variableSite t) (first t)) p) hs
      (state u (v i) (z i)) M (pinLimit M d) (failLimit M d) := by
    obtain ⟨x,y,a,h,k⟩ := source i
    rw [k]
    exact (sampleRun t p r s x y a h l cat size).1
  let ps := fun i => Classical.choose (cert i)
  have bound (i : Fin n) : bill (Stage.point u i) (hs.map Mark.item) ≤
      bill (Stage.point u i) (gs.map Mark.item) := by
    rw [s.1]
    exact noGrowth _ _ _
  refine finalTests (P:=pinLimit M d) (E:=failLimit M d) (D:=D) fair same pos law small
    u hs s.2.2.1 width (fun i hi => Nat.le_trans (bound i) (two i hi)) v z ps ed ?_ ?_ agree
    (fun a i hi => Nat.le_trans (bound i) (inc a i hi)) budget failures
  · intro i
    obtain ⟨j,_,len,c⟩ := Classical.choose_spec (cert i)
    exact ⟨j,len,c⟩
  · intro i
    obtain ⟨_,len,_⟩ := Classical.choose_spec (cert i)
    exact len

end Sparse.Stage
#print axioms Sparse.Stage.noGrowth
#print axioms Sparse.Stage.sampleRun
#print axioms Sparse.Stage.fromChain
