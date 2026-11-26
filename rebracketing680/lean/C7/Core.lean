import Lean

namespace C7
/-- Coordinates B, N, A, D, H after removing O and identifying V with H. -/
structure Vec where
  b : Int
  n : Int
  a : Int
  d : Int
  h : Int
deriving DecidableEq, Repr, Inhabited

def zero : Vec := ⟨0,0,0,0,0⟩
def add (x y : Vec) : Vec := ⟨x.b+y.b,x.n+y.n,x.a+y.a,x.d+y.d,x.h+y.h⟩
def neg (x : Vec) : Vec := ⟨-x.b,-x.n,-x.a,-x.d,-x.h⟩
def sm (t : Int) (x : Vec) : Vec := ⟨t*x.b,t*x.n,t*x.a,t*x.d,t*x.h⟩
def dot (x y : Vec) : Int := x.b*y.b+x.n*y.n+x.a*y.a+x.d*y.d+x.h*y.h

structure Linear (f : Vec → Int) : Prop where
  plus : ∀ x y, f (add x y) = f x + f y
  scale : ∀ t x, f (sm t x) = t * f x

theorem linearDot (y : Vec) : Linear (fun x => dot x y) := by
  constructor
  · intro x z
    simp only [dot,add,Int.add_mul]
    omega
  · intro t x
    simp only [dot,sm,Int.mul_add,Int.mul_assoc]

abbrev Term := Nat × Vec
def mixture : List Term → Vec
  | [] => zero
  | (a,x)::xs => add (sm a x) (mixture xs)

def val (f : Vec → Int) : List Term → Int
  | [] => 0
  | (a,x)::xs => (a:Int) * f x + val f xs

theorem evalMixture {f : Vec → Int} (hf : Linear f) (ts : List Term) :
    f (mixture ts) = val f ts := by
  induction ts with
  | nil =>
    have h := hf.scale 0 zero
    simpa [mixture,val,sm,zero] using h
  | cons q qs ih =>
    rcases q with ⟨a,x⟩
    simp only [mixture,val,hf.plus,hf.scale,ih]

theorem valNonneg {f : Vec → Int} (ts : List Term)
    (h : ∀ q ∈ ts, 0 < f q.2) : 0 ≤ val f ts := by
  induction ts with
  | nil => exact Int.le_refl _
  | cons q qs ih =>
    rcases q with ⟨a,x⟩
    have hx := h (a,x) (List.Mem.head _)
    have ht := ih (fun q hq => h q (List.Mem.tail _ hq))
    exact Int.add_nonneg (Int.mul_nonneg (Int.ofNat_zero_le _) (Int.le_of_lt hx)) ht

theorem valPositive {f : Vec → Int} (ts : List Term)
    (h : ∀ q ∈ ts, 0 < f q.2) (hp : ∃ q ∈ ts, 0 < q.1) : 0 < val f ts := by
  induction ts with
  | nil => rcases hp with ⟨q,hq,_⟩; cases hq
  | cons q qs ih =>
    rcases q with ⟨a,x⟩
    have hx := h (a,x) (List.Mem.head _)
    have ht := fun q (hq : q ∈ qs) => h q (List.Mem.tail _ hq)
    rcases hp with ⟨r,hr,ha⟩
    cases hr with
    | head =>
      have aPos : (0:Int) < (a:Int) := by omega
      exact Int.add_pos_of_pos_of_nonneg (Int.mul_pos aPos hx) (valNonneg qs ht)
    | tail _ hr =>
      exact Int.add_pos_of_nonneg_of_pos
        (Int.mul_nonneg (Int.ofNat_zero_le _) (Int.le_of_lt hx)) (ih ht ⟨r,hr,ha⟩)

def Covered (rays : List Vec) (x : Vec) : Prop :=
  ∀ f : Vec → Int, Linear f → (∀ r ∈ rays, 0 < f r) → 0 < f x

def coverCheck (rays : List Vec) (x : Vec) (k : Int) (ts : List Term) : Bool :=
  decide (0 < k) && decide (sm k x = mixture ts) &&
    ts.all (fun q => decide (q.2 ∈ rays)) && ts.any (fun q => decide (0 < q.1))

theorem coverSound {rays x k ts} (hc : coverCheck rays x k ts = true) : Covered rays x := by
  simp only [coverCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true] at hc
  obtain ⟨⟨⟨hk,he⟩,hm⟩,hp⟩ := hc
  intro f hf hpos
  have ht := valPositive ts (fun q hq => hpos q.2 (hm q hq)) hp
  have hv := congrArg f he
  rw [hf.scale,evalMixture hf] at hv
  have hz : 0 < k * f x := hv ▸ ht
  by_cases hn : 0 < f x
  · exact hn
  have hneg : f x ≤ 0 := by omega
  have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hk) hneg
  exact False.elim ((Int.not_lt.mpr this) hz)
end C7
