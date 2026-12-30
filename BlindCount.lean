import BadCenters

namespace Sparse.Neighborhood
open Sparse.Affine Sparse.Switch
open scoped Classical
variable {n j K : Nat} {α β : Type}

theorem plus (s : List α) (f g : α → Nat) :
    (s.map fun i => f i + g i).sum = (s.map f).sum + (s.map g).sum := by
  induction s <;> simp_all <;> omega

theorem transpose (s : List α) (t : List β) (f : α → β → Nat) :
    (s.map fun i => (t.map (f i)).sum).sum =
      (t.map fun c => (s.map fun i => f i c).sum).sum := by
  induction s with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    induction t with
    | nil => rfl
    | cons c t ih => rw [List.map_cons,List.sum_cons,Nat.zero_add];exact ih
  | cons i s ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact (plus t (f i) (fun c => (s.map fun r => f r c).sum)).symm

theorem restrict (s : List α) (p : α → Bool) (f : α → Nat)
    (zero : ∀ i, p i = false → f i = 0) :
    (s.map f).sum = ((s.filter p).map f).sum := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases e : p a with
    | false => simp [e,zero a e,ih]
    | true => simp [e,ih]

theorem countTrue (s : List α) (p : α → Bool) :
    (s.map fun i => bit (p i)).sum = (s.filter p).length := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [List.map_cons,List.sum_cons,ih]; cases e : p a <;> simp [e,bit,Nat.add_comm]

noncomputable def able (b : Board n j K) (x : Vec n) (i : Fin n) (c : Fin j) :=
  decide (capable b c x i)

noncomputable def tally (b : Board n j K) (x : Vec n) (c : Fin j) :=
  ((List.finRange n).filter fun i => able b x i c).length

theorem oneCenter (b : Board n j K) (x : Vec n) (c : Fin j) :
    tally b x c ≤ 1 + (if Bad b c then K else 0) := by
  let l := (List.finRange n).filter fun i => able b x i c
  have nd : l.Nodup := (List.nodup_finRange _).filter _
  have cap (i) (hi : i ∈ l) : capable b c x i :=
    of_decide_eq_true (List.mem_filter.mp hi).2
  change l.length ≤ _
  split
  · have sub : l ⊆ b.sites c := fun i hi => (cap i hi).1
    have := Nat.le_trans (nd.length_le_of_subset sub) (b.width c)
    omega
  · next e =>
      cases z : l with
      | nil => simp
      | cons i t =>
        have sub : l ⊆ [i] := by
          intro k hk
          have m : i ∈ l := by rw [z];simp
          exact List.mem_singleton.mpr (Classical.byContradiction fun ne =>
            e ⟨x,k,i,ne,cap k hk,cap i m⟩)
        rw [← z]
        exact nd.length_le_of_subset sub

theorem allCenters (b : Board n j K) (x : Vec n) :
    ((List.finRange j).map (tally b x)).sum ≤ j + K*(badList b).length := by
  generalize h : List.finRange j = s
  unfold badList
  rw [h]
  suffices ((s.map (tally b x)).sum ≤ s.length + K*(s.filter fun c => decide (Bad b c)).length) by simpa [← h] using this
  clear h
  induction s with
  | nil => simp
  | cons c s ih =>
    have v := oneCenter b x c
    by_cases e : Bad b c <;> simp only [List.filter_cons,List.map_cons,List.sum_cons,
      List.length_cons,decide_eq_true_eq,e,↓reduceIte,Nat.mul_succ] at v ⊢ <;> omega

structure Profile (b : Board n j K) where
  internal : Fin n → Bool
  legal : ∀ i, internal i = true → b.ord i = true ∧ (readers b i).length = 1

def hidden (b : Board n j K) (x : Vec n) (i : Fin n) (c : Fin j) :=
  bit (decide (delta (b.out c) x i = 0))

def tax (b : Board n j K) (p : Profile b) (x : Vec n) (i : Fin n) :=
  if p.internal i then 1 else
    if b.ord i then ((readers b i).map (hidden b x i)).sum else 0

theorem perSite (b : Board n j K) (p : Profile b) (x : Vec n) (i : Fin n) :
    tax b p x i ≤ ((List.finRange j).map fun c => bit (able b x i c)).sum := by
  rw [restrict _ (fun c => decide (i ∈ b.sites c)) _ (by
    intro c hc
    have w : ¬ capable b c x i := fun z => (of_decide_eq_false hc) z.1
    simp [able,w,bit])]
  change tax b p x i ≤ ((readers b i).map fun c => bit (able b x i c)).sum
  by_cases u : b.ord i = true
  · have t := b.twice i u
    change (readers b i).length ≤ 2 at t
    have out (d) (hd : d ∉ readers b i) : delta (b.out d) x i = 0 := by
      have a := insensitive (b.loc d) x i (fun v => hd ((sees _ _ _).mpr v))
      simp [delta,a,bit]
    unfold tax
    rw [ite_eq_left u]
    cases e : readers b i with
    | nil =>
      have no : p.internal i ≠ true := fun v => by simpa [e] using (p.legal i v).2
      simp [no]
    | cons c l =>
      have mc : i ∈ b.sites c := (sees _ _ _).mp (by simp [e])
      cases l with
      | nil =>
        have yes : capable b c x i := ⟨mc,u,fun d ne => out d (by simp [e,ne])⟩
        simp [able,yes,bit,hidden]
        split <;> first | omega | split <;> omega
      | cons d r =>
        have z : r = [] := by rw [e] at t;simpa using t
        subst r
        have md : i ∈ b.sites d := (sees _ _ _).mp (by simp [e])
        have no : p.internal i ≠ true := fun v => by simpa [e] using (p.legal i v).2
        have a : hidden b x i d ≤ bit (able b x i c) := by
          by_cases h : delta (b.out d) x i = 0
          · have y : capable b c x i := ⟨mc,u,fun k ne => by
              by_cases r : k = d
              · exact r ▸ h
              exact out k (by simp [e,ne,r])⟩
            simp [hidden,able,y,h]
          simp [hidden,h,bit]
        have v : hidden b x i c ≤ bit (able b x i d) := by
          by_cases h : delta (b.out c) x i = 0
          · have y : capable b d x i := ⟨md,u,fun k ne => by
              by_cases r : k = c
              · exact r ▸ h
              exact out k (by simp [e,ne,r])⟩
            simp [hidden,able,y,h]
          simp [hidden,h,bit]
        simp only [no,Bool.false_eq_true,↓reduceIte,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
        omega
  · have no : p.internal i ≠ true := fun v => u (p.legal i v).1
    simp [tax,no,u]


theorem monotone (s : List α) (f g : α → Nat) (h : ∀ i, f i ≤ g i) :
    (s.map f).sum ≤ (s.map g).sum := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons i s ih => exact Nat.add_le_add (h i) ih

theorem budget (b : Board n j K) (p : Profile b) (x : Vec n) :
    ((List.finRange n).map (tax b p x)).sum ≤ j + K*(badList b).length := by
  refine Nat.le_trans (monotone _ _ _ (perSite b p x)) ?_
  rw [transpose _ _ (fun i c => bit (able b x i c))]
  simp only [countTrue]
  exact allCenters b x

end Sparse.Neighborhood
#print axioms Sparse.Neighborhood.plus
#print axioms Sparse.Neighborhood.transpose
#print axioms Sparse.Neighborhood.restrict
#print axioms Sparse.Neighborhood.countTrue
#print axioms Sparse.Neighborhood.oneCenter
#print axioms Sparse.Neighborhood.allCenters
#print axioms Sparse.Neighborhood.perSite
#print axioms Sparse.Neighborhood.monotone
#print axioms Sparse.Neighborhood.budget
