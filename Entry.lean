import FinalTests

namespace Sparse.Stage
open Sparse.Elim Sparse.Pack Sparse.Cut
variable {ι : Type} {m w M E P d : Nat}

def indexed (t : Chain ι) : List (Guard (Label t)) :=
  (system t).map fun c => ⟨equation c,c.target⟩

theorem indexValid (t : Chain ι) :
    (indexed t).map Mark.item = forest t ∧ ∀ g ∈ indexed t, Valid id g := by
  refine ⟨by simp [indexed,forest],?_⟩
  intro g hg i hi
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hg
  change c.target = some i at hi
  change Exposed i (equation c)
  rw [equation,hi]
  exact ⟨_,.neg (.right _ .here)⟩

theorem seed (t : Chain (Source m w)) (x : Fin m → Bool) (z : Fin w → Bool)
    (a : Wire t → Bool) (h : Solves t (feed x z) a)
    (l : List (Fin m → Bool)) (catalog : ∀ y, Accept (eval t) y → y ∈ l) :
    Certified (env t x z a) (variableSite t) [] ((indexed t).map Mark.item)
      (catalogFor t z l) 0 := by
  rw [(indexValid t).1]
  refine ⟨_,List.Sublist.refl _,Nat.le_refl _,?_⟩
  simpa using start t x z a h l catalog

def Ensemble (can : ι → Prop) (rs : List (Guard ι)) (x : ι → Bool) (M P E : Nat) :=
  ∃ ps : List ι, ∃ l : List (ι → Bool), ps.length ≤ P ∧ l.length ≤ 2^M ∧
    Certified x can ps (rs.map Mark.item) l E

theorem advance {can : ι → Prop} (p : ι → Bool) (rs : List (Guard ι))
    (valid : ∀ r ∈ rs, Valid id r) (policy : ∀ i, p i = true → can i)
    (nd : ((predictions p (rs.map Mark.item)).map Prod.fst).Nodup)
    (size : LocalSize p (rs.map Mark.item) d) :
    ∃ gs : List (Guard ι), ∃ ws : List (Write ι),
      gs.map Mark.item = reduced p (rs.map Mark.item) ∧
      ws.map Mark.item = predictions p (rs.map Mark.item) ∧
      (∀ g ∈ gs, Valid id g) ∧ (∀ w ∈ ws, Valid Prod.snd w) ∧
      (targets gs ++ targets ws).Perm (remove p (targets rs)) ∧
      (∀ w : ι → Nat,
        charge w gs + charge w ws = charge (fun i => if p i then 0 else w i) rs ∧
        consumers id w gs + consumers Prod.snd w ws =
          consumers id (fun i => if p i then 0 else w i) rs) ∧
      Chunks p rs ws ∧ ∀ x M P E, Ensemble can rs x M P E →
        Ensemble (fun i => can i ∧ p i = false) gs x M (P+(P+M)*d) ((E+P+M)*d) ∧
        ((ws.map Mark.item).filter (wrong x)).length ≤ (E+P+M)*d := by
  obtain ⟨gs,ws,a,b,c,e,f,j,g⟩ := charged p rs valid
  refine ⟨gs,ws,a,b,c,e,f,g,j,?_⟩
  rintro x m' j k ⟨ps,l,hp,hl,u⟩
  obtain ⟨more,hm,cert,err⟩ := pass u p policy nd hl size
  have bound := Nat.mul_le_mul_right d (show k+ps.length+m' ≤ k+j+m' by omega)
  rw [b]
  refine ⟨⟨ps++more,l,?_,hl,?_⟩,Nat.le_trans err bound⟩
  · rw [List.length_append]
    exact Nat.add_le_add hp (Nat.le_trans hm (Nat.mul_le_mul_right d (by omega)))
  · rw [a]
    obtain ⟨ts,sub,le,ok⟩ := cert
    exact ⟨ts,sub,Nat.le_trans le (Nat.add_le_add_left bound _),ok⟩

end Sparse.Stage
#print axioms Sparse.Stage.indexValid
#print axioms Sparse.Stage.seed
#print axioms Sparse.Stage.advance
