import C7.Form
import C7.Rays
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace C7

/-- Boolean enumeration with a semantic statement for any bounded natural. -/
def below : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, p => p n && below n p

theorem belowSound {p : Nat → Bool} {n} (h : below n p = true) {i} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have ⟨h₁,h₂⟩ := (Bool.and_eq_true_iff _ _).mp h
    by_cases e : i = n
    · simpa [e] using h₁
    · exact ih h₂ (by omega)

def axes : List Vec := [⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,0,0,1,0⟩,⟨0,0,0,0,1⟩]
def directions := axes ++ lowers.toList
def coords (r : Vec) : List Int := [r.b,r.n,r.a,r.d,r.h]
def norm (r : Vec) : Nat := ((coords r).map Int.natAbs).foldl max 0

/-- Tensor-product interpolation numerators; exact reconstruction is checked below. -/
def products : List (Int × Int) → List Int
  | [] => [1]
  | (a,b)::xs =>
    let rest := products xs
    (rest.map (a * ·)) ++ (rest.map (b * ·))

def interpolate (boxLow boxHigh : List Int) (corners : List Vec) (r : Vec) : Int × List Term :=
  let den := 1000*r.b
  let nums := [1000*r.n,1000*r.a+310*r.n,1000*r.d+500*r.n,1000*r.h-326*r.n]
  let pairs := nums.zip (boxLow.zip boxHigh)
  let factors := pairs.map (fun (z,lo,hi) => (den*hi-10000000*z,10000000*z-den*lo))
  let coeffs := products factors
  let terms := (coeffs.zip corners).map (fun (c,x) => (c.toNat,x))
  ((coeffs.foldl (·+·) 0)*10000000000/r.b,terms)

def gap (i : Nat) : Vec := add wStar (neg (row i))
def buildDirection (lowers : Array Vec) (d : Vec) : List Term :=
  let n := norm d
  let target := sm 100000000 d
  let r := (lowers.find? (fun v =>
    let u := sm n v
    decide (u.b ≤ target.b ∧ u.n ≤ target.n ∧ u.a ≤ target.a ∧ u.d ≤ target.d ∧ u.h ≤ target.h))).getD zero
  let rem := add (sm 100000000 d) (neg (sm n r))
  (n,r)::(((coords rem).zip axes).map (fun (c,x) => (c.toNat,x)))

def ctxOK (i : Nat) : Bool :=
  let r := row i
  let (k,ts) := interpolate boxLow boxHigh corners r
  coverCheck corners r k ts

def dirOK (i : Nat) : Bool :=
  (i == 0 || i == 8) || coverCheck directions (gap i) 100000000 (buildDirection lowers (gap i))

theorem all_contexts : below 16384 ctxOK = true := by native_decide
theorem all_directions : below 16384 dirOK = true := by native_decide

def cornerOK : Bool := corners.all (fun y => corners.all (fun z => corners.all (fun t =>
  let w := weights y z t
  directions.all (fun r => decide (0 < dot r w)))))
theorem all_corners : cornerOK = true := by native_decide

theorem ctxCov {i : Nat} (hi : i < 16384) : Covered corners (row i) := by
  have h := belowSound all_contexts hi
  exact coverSound h

theorem dirCov {i : Nat} (hi : i < 16384) (h0 : i ≠ 0) (h8 : i ≠ 8) :
    Covered directions (gap i) := by
  have h := belowSound all_directions hi
  simp [dirOK,h0,h8] at h
  exact coverSound h

theorem positiveCorners {r y z t : Vec} (hr : r ∈ directions)
    (hy : y ∈ corners) (hz : z ∈ corners) (ht : t ∈ corners) : 0 < form r y z t := by
  have h := all_corners
  simp only [cornerOK,List.all_eq_true,decide_eq_true_eq] at h
  exact h y hy z hz t ht r hr

theorem improvement {i j k l : Nat} (hi : i < 16384) (hj : j < 16384) (hk : k < 16384)
    (hl : l < 16384) (h0 : i ≠ 0) (h8 : i ≠ 8) :
    form (row i) (row j) (row k) (row l) < form wStar (row j) (row k) (row l) := by
  have positive : 0 < form (gap i) (row j) (row k) (row l) := by
    apply dirCov hi h0 h8 _ (lin₀ _ _ _)
    intro r hr
    apply ctxCov hj _ (lin₁ _ _ _)
    intro y hy
    apply ctxCov hk _ (lin₂ _ _ _)
    intro z hz
    apply ctxCov hl _ (lin₃ _ _ _)
    intro t ht
    exact positiveCorners hr hy hz ht
  have id : add (gap i) (row i) = wStar := by
    simp only [gap,add,neg,Int.add_assoc,Int.add_left_neg,Int.add_zero]
  have h := (lin₀ (row j) (row k) (row l)).plus (gap i) (row i)
  change form (add (gap i) (row i)) _ _ _ = _ at h
  rw [id] at h
  change _ = form (gap i) (row j) (row k) (row l) + form (row i) (row j) (row k) (row l) at h
  omega
end C7
