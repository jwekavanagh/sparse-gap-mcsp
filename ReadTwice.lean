import LocalCost

namespace Sparse.Affine
variable {n : Nat}

/-- A rate is doubled so that the bottom reserve is integral.
The factor 2^K gives all layer averages a common denominator. -/
structure Rate where
  actual : Nat
  mean : Nat
  blindMean : Nat
  reserve : Nat

def combine (a b : Rate) : Rate :=
  ⟨a.actual+b.actual,a.mean+b.mean,a.blindMean+b.blindMean,a.reserve+b.reserve⟩

def bounded (K : Nat) (a : Rate) :=
  2*a.mean ≤ 2*a.blindMean + 2^K * a.reserve

theorem combineBound {K a b} (ha : bounded K a) (hb : bounded K b) :
    bounded K (combine a b) := by
  simp only [bounded,combine,Nat.mul_add] at *
  omega

def credit (up : Bool) : Layer n → Nat
  | .path _ => bit (!up)
  | _ => 0

def rate (K : Nat) (x : Vec n) (up : Bool) (t : Layer n) : Rate :=
  let scale := 2^(K-(coords t).length)
  ⟨(pay up x t).net,
   scale * vary (coords t) x (fun y => (pay up y t).net),
   scale * vary (coords t) x (obscured t),credit up t⟩

def proper (K : Nat) (t : Layer n) := (coords t).Nodup ∧ (coords t).length ≤ K

theorem localCredit (t : Layer n) (up : Bool) (h : (coords t).Nodup) (x : Vec n) :
    2 * vary (coords t) x (fun y => (pay up y t).net) ≤
    2 * vary (coords t) x (obscured t) + 2^(coords t).length * credit up t := by
  cases t with
  | path a => exact localCost (.path a) up h x
  | ordinary b => exact localCost (.ordinary b) true h x
  | empty g => exact localCost (.empty g) true h x

theorem rateBound (K : Nat) (x : Vec n) (up : Bool) (t : Layer n) (ok : proper K t) :
    bounded K (rate K x up t) := by
  have e : 2^(K-(coords t).length) * 2^(coords t).length = 2^K := by
    rw [← Nat.pow_add,Nat.sub_add_cancel ok.2]
  have p := Nat.mul_le_mul_left (2^(K-(coords t).length)) (localCredit t up ok.1 x)
  rw [Nat.mul_add,Nat.mul_left_comm _ 2,Nat.mul_left_comm (2^(K-(coords t).length)) 2,
    ← Nat.mul_assoc _ (2^(coords t).length),e] at p
  exact p

def clean (K : Nat) : Cluster n → Prop
  | .base t _ => proper K t
  | .join t _ l r => proper K t ∧ clean K l ∧ clean K r

def aggregate (K : Nat) (x : Vec n) : Cluster n → Rate
  | .base t _ => rate K x false t
  | .join t _ l r =>
    combine (combine (rate K x true t) (aggregate K x l)) (aggregate K x r)

theorem clusterBound (K : Nat) (x : Vec n) (t : Cluster n) (ok : clean K t) :
    bounded K (aggregate K x t) ∧ (aggregate K x t).actual = net x t := by
  induction t with
  | base a h => exact ⟨rateBound K x false a ok,rfl⟩
  | join a g l r ih jh =>
    obtain ⟨b,c,d⟩ := ok
    obtain ⟨u,i⟩ := ih c
    obtain ⟨v,j⟩ := jh d
    exact ⟨combineBound (combineBound (rateBound K x true a b) u) v,
      by simp only [aggregate,combine,i,j,rate,net]⟩

def rates (K : Nat) (x : Vec n) : List (Cluster n) → Rate
  | [] => ⟨0,0,0,0⟩
  | t::ts => combine (aggregate K x t) (rates K x ts)

theorem ratesBound (K : Nat) (x : Vec n) (ts : List (Cluster n))
    (ok : ∀ t ∈ ts, clean K t) :
    bounded K (rates K x ts) ∧ (rates K x ts).actual = extra x ts := by
  induction ts with
  | nil => exact ⟨by simp [rates,bounded],rfl⟩
  | cons t ts ih =>
    obtain ⟨u,i⟩ := clusterBound K x t (ok t (by simp))
    obtain ⟨v,j⟩ := ih (fun s h => ok s (by simp [h]))
    exact ⟨combineBound u v,by simp only [rates,combine,i,j,extra,List.map_cons,List.sum_cons]⟩

/-- Each sample can have its own hidden values, protected pins, visible
specializations, simplified layers, and covering list. -/
structure Sample (n : Nat) where
  x : Vec n
  ts : List (Cluster n)
  pins : List (Row n)

def Small (s : Sample n) (M : Nat) :=
  ∃ catalog : List (Vec n), catalog.length ≤ 2^M ∧
    ∀ y, Holds s.x s.pins y →
      (∀ t ∈ s.ts, output y t = output s.x t) → y ∈ catalog

def valid (s : Sample n) (K M L T e : Nat) :=
  Small s M ∧ (∀ t ∈ s.ts, clean K t) ∧
  (rates K s.x s.ts).reserve ≤ L ∧ lengthBudget s.ts ≤ 2*L+T+e

def obs (K : Nat) (s : Sample n) := rates K s.x s.ts

theorem sampleBound (s : Sample n) (K M L T e : Nat) (h : valid s K M L T e) :
    n ≤ M+s.pins.length+(2*L+T+e)+(obs K s).actual ∧
    2*(obs K s).mean ≤ 2*(obs K s).blindMean + 2^K * L := by
  obtain ⟨⟨c,b,lift⟩,ok,r,w⟩ := h
  obtain ⟨j,d⟩ := ratesBound K s.x s.ts ok
  have p := forestDimension s.ts s.x s.pins c M b lift
  unfold bounded at j
  have a := Nat.mul_le_mul_left (2^K) r
  unfold obs
  omega

/-- Weighted finite read-twice inequality. The two nonlocal inputs
are exposed explicitly: comparison of actual and independently
resampled net charges, and the local-alternatives blindness cap.
All hidden targets cost 12 rather than 27. -/
theorem readTwice (K M L T e : Nat) (p : Law (Sample n))
    (pos : 0 < mass p)
    (support : ∀ f g, (∀ s, valid s K M L T e → f s ≤ g s) → p.M f ≤ p.M g)
    (comparison : 2^K * p.M (fun s => (obs K s).actual) ≤
        p.M (fun s => (obs K s).mean) + 2^K * (mass p * e))
    (alternatives : 2^K * p.M (fun s => s.pins.length) +
        p.M (fun s => (obs K s).blindMean) ≤ 2^K * (mass p * (2*L+T+e))) :
    6*n ≤ 27*L+12*T+6*M+18*e := by
  have a := support (fun _ => n)
    (fun s => M+s.pins.length+(2*L+T+e)+(obs K s).actual)
    (fun s h => (sampleBound s K M L T e h).1)
  have b := support (fun s => 2*(obs K s).mean)
    (fun s => 2*(obs K s).blindMean + 2^K * L)
    (fun s h => (sampleBound s K M L T e h).2)
  simp only [p.add,constM p] at a
  simp only [p.add,leftScale p,constM p] at b
  have c := Nat.mul_le_mul_left (2^K) a
  have z : 0 < 2^K * mass p := Nat.mul_pos (Nat.pow_pos (by decide)) pos
  apply Nat.le_of_mul_le_mul_left _ z
  simp only [Nat.mul_add,Nat.mul_assoc,
    Nat.mul_left_comm (mass p) 2,Nat.mul_left_comm (2^K) 2,
    Nat.mul_left_comm (mass p) 6,Nat.mul_left_comm (2^K) 6,
    Nat.mul_left_comm (mass p) 27,Nat.mul_left_comm (2^K) 27,
    Nat.mul_left_comm (mass p) 12,Nat.mul_left_comm (2^K) 12,
    Nat.mul_left_comm (mass p) 18,Nat.mul_left_comm (2^K) 18] at c b comparison alternatives ⊢
  omega

end Sparse.Affine
#print axioms Sparse.Affine.combineBound
#print axioms Sparse.Affine.localCredit
#print axioms Sparse.Affine.rateBound
#print axioms Sparse.Affine.clusterBound
#print axioms Sparse.Affine.ratesBound
#print axioms Sparse.Affine.sampleBound
#print axioms Sparse.Affine.readTwice

