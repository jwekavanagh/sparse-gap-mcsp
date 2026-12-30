import Switch
import Sensitivity

namespace Sparse.Switch
open Sparse.Affine
variable {n : Nat} {α : Type}

def matchesOne (a b c : Bool → Bool) := ∀ h, a h = b h ∨ a h = c h

theorem alternatives (a b c : Bool → Bool) :
    matchesOne a b c ∨ matchesOne b a c ∨ matchesOne c a b := by
  have z : ∀ i j k l m r : Bool,
      ((i=k ∨ i=m) ∧ (j=l ∨ j=r)) ∨
      ((k=i ∨ k=m) ∧ (l=j ∨ l=r)) ∨
      ((m=i ∨ m=k) ∧ (r=j ∨ r=l)) := by decide
  simpa only [matchesOne,Bool.forall_bool] using
    z (a false) (a true) (b false) (b true) (c false) (c true)

theorem three (f : α → Bool → Bool) (x y z : α)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ a ∈ [x,y,z], ∀ h, ∃ b ∈ [x,y,z], b ≠ a ∧ f b h = f a h := by
  rcases alternatives (f x) (f y) (f z) with i|j|k
  · refine ⟨x,by simp,fun h => ?_⟩
    exact (i h).elim (fun e => ⟨y,by simp,xy.symm,e.symm⟩) (fun e => ⟨z,by simp,xz.symm,e.symm⟩)
  · refine ⟨y,by simp,fun h => ?_⟩
    exact (j h).elim (fun e => ⟨x,by simp,xy,e.symm⟩) (fun e => ⟨z,by simp,yz.symm,e.symm⟩)
  · refine ⟨z,by simp,fun h => ?_⟩
    exact (k h).elim (fun e => ⟨x,by simp,xz,e.symm⟩) (fun e => ⟨y,by simp,yz,e.symm⟩)

theorem invisible (f : Fn n) (x : Vec n) (i : Fin n) (h : delta f x i = 0) :
    f (toggle x i) = f x := by
  have u : ∀ a b c d : Bool, bit ((a ^^ b) || (c ^^ d)) = 0 → b = a ∧ d = c := by decide
  have k := u (f x false) (f (toggle x i) false) (f x true) (f (toggle x i) true) h
  funext b; cases b
  · exact k.1
  · exact k.2

theorem genuine (x : Vec n) (i : Fin n) : x ≠ toggle x i := by
  intro e
  have h := congrFun e i
  simp [toggle] at h

theorem violation (center : Fn n) (remote : List (Fn n)) (x : Vec n)
    (i j : Fin n) (ne : i ≠ j)
    (blind : ∀ g ∈ remote, delta g x i = 0 ∧ delta g x j = 0) :
    ∃ a ∈ [x,toggle x i,toggle x j], ∀ h, ∃ s : Vec n,
      (∃ k, s k = true) ∧ (∀ k, k ≠ i → k ≠ j → s k = false) ∧
      center (change s a) h = center a h ∧
      ∀ g ∈ remote, g (change s a) = g a := by
  have d : toggle x i ≠ toggle x j := by
    intro e
    have l := congrFun e i
    simp [toggle,ne] at l
  obtain ⟨a,ha,f⟩ := three center x _ _ (genuine x i) (genuine x j) d
  refine ⟨a,ha,fun h => ?_⟩
  obtain ⟨b,hb,ba,eq⟩ := f h
  let s := fun k => a k ^^ b k
  have c : change s a = b := by funext k; simp [change,s]
  have other (v) (hv : v ∈ [x,toggle x i,toggle x j]) (k) (u : k ≠ i) (w : k ≠ j) :
      v k = x k := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl <;> simp [toggle,u,w]
  refine ⟨s,?_,fun k u w => by simp [s,other a ha k u w,other b hb k u w],c ▸ ?_,?_⟩
  · apply Classical.byContradiction
    intro n
    apply ba
    rw [← c]
    funext k
    have z : s k ≠ true := fun e => n ⟨k,e⟩
    simp [change,z]
  · exact eq
  · intro g hg
    obtain ⟨u,v⟩ := blind g hg
    have same (r) (hr : r ∈ [x,toggle x i,toggle x j]) : g r = g x := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl
      · rfl
      · exact invisible g x i u
      · exact invisible g x j v
    rw [c,same b hb,same a ha]

theorem transport (f : Fn n) (sites : List (Fin n)) (localF : Local sites f)
    (a v s : Vec n) (matchAt : ∀ i ∈ sites, v i = a i) :
    f v = f a ∧ f (change s v) = f (change s a) :=
  ⟨localF _ _ matchAt,localF _ _ (fun i hi => by simp [change,matchAt i hi])⟩

theorem pattern (center : Fn n) (remote : List (Fn n)) (x : Vec n)
    (i j : Fin n) (ne : i ≠ j)
    (blind : ∀ g ∈ remote, delta g x i = 0 ∧ delta g x j = 0)
    (sites : List (Fin n)) (localF : ∀ g ∈ center :: remote, Local sites g) :
    ∃ a : Vec n, ∀ v : Vec n, (∀ k ∈ sites, v k = a k) → ∀ h, ∃ s : Vec n,
      (∃ k, s k = true) ∧ (∀ k, k ≠ i → k ≠ j → s k = false) ∧
      center (change s v) h = center v h ∧
      ∀ g ∈ remote, g (change s v) = g v := by
  obtain ⟨a,_,ha⟩ := violation center remote x i j ne blind
  refine ⟨a,fun v hv h => ?_⟩
  obtain ⟨s,k,u,e,r⟩ := ha h
  refine ⟨s,k,u,?_,?_⟩
  · have b := transport center sites (localF _ (by simp)) a v s hv
    rw [b.2,b.1,e]
  · intro g hg
    have b := transport g sites (localF _ (List.mem_cons_of_mem _ hg)) a v s hv
    rw [b.2,b.1,r _ hg]

end Sparse.Switch
#print axioms Sparse.Switch.alternatives
#print axioms Sparse.Switch.three
#print axioms Sparse.Switch.invisible
#print axioms Sparse.Switch.genuine
#print axioms Sparse.Switch.violation
#print axioms Sparse.Switch.transport
#print axioms Sparse.Switch.pattern
