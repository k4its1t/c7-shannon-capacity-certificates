import Certificate

namespace Barrier
open Inan700
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def word (a b c d : Nat) := a+16*b+256*c+4096*d
-- Large rows in order A,B,C,D,E,J,K; small rows F,G,H,I.
def lrow : Nat → Nat
  | 0 => word 1 1 1 4 | 1 => word 1 1 1 5 | 2 => word 1 1 1 6
  | 3 => word 1 1 7 6 | 4 => word 1 7 1 5 | 5 => word 7 1 1 5
  | _ => word 7 7 1 5
def srow : Nat → Nat
  | 0 => word 4 6 1 6 | 1 => word 5 6 1 6 | 2 => word 5 6 7 6 | _ => word 6 6 1 6
def windows := (List.range 7).map lrow ++ (List.range 4).map srow
def separators (a b : Nat) := (List.range 4).filter fun k =>
  !closeTable[entry a k]![entry b k]!
def rowStat (w : Nat) : Nat × Nat := Id.run do
  let mut f : Flags := ⟨0,1,0,0⟩
  for p in [:4] do f := mulFlags f stats[entry w p]!
  return (f.mass, f.empty+f.odd)
def tableOK : Bool := Id.run do
  let ws := codes[0]!
  if ws.length != 59 || atoms.size != 14 then return false
  if ws[21]! != srow 2 || ws[57]! != lrow 6 then return false
  let fixed := ((List.range ws.length).filter fun i => i != 21 && i != 57).map fun i => ws[i]!
  let m := masks 4 fixed.toArray
  let mut cnt := 0
  for a in [:14] do
    for b in [:14] do
      for c in [:14] do
        for d in [:14] do
          if (m[0]![a]! &&& m[1]![b]! &&& m[2]![c]! &&& m[3]![d]!) == 0 then
            if !windows.contains (word a b c d) then return false
            cnt := cnt+1
  if cnt != 11 then return false
  if windows.map rowStat !=
      [(267089984,52450896),(267089984,52450896),(267089984,52450896),
       (267089984,52620640),(267089984,52620640),(267089984,52620640),
       (267089984,52795328),(164864,59328),(164864,59328),(164864,59776),(164864,59328)] then return false
  if !(List.range 7).all (fun i => (List.range 7).all (fun j => (separators (lrow i) (lrow j)).isEmpty)) then return false
  if !(List.range 4).all (fun i => (List.range 4).all (fun j => (separators (srow i) (srow j)).isEmpty)) then return false
  if !(List.range 7).all (fun i => (List.range 4).all (fun j =>
    (!(separators (lrow i) (srow j)).isEmpty) == (i != 6 || j == 1 || j == 2))) then return false
  -- For D -> E all fixed rows except 23,28,30 retain a permanent separator.
  for i in [:59] do
    if i != 21 && i != 57 then
      let o := separators (lrow 3) ws[i]!
      let n := separators (lrow 4) ws[i]!
      if i == 23 then
        if o != [3] || n != [2] then return false
      else if i == 28 then
        if o != [1] || n != [3] then return false
      else if i == 30 then
        if o != [1] || n != [2] then return false
      else if !(o.any n.contains) then return false
  let o := separators (lrow 3) (srow 3)
  let n := separators (lrow 4) (srow 3)
  return o.any n.contains && pairs[0]! == (18185380033,5420089920+175136)
theorem verified_tables : tableOK = true := by native_decide

abbrev State := Fin 7 × Fin 4
def gain (s : State) : Int :=
  (if s.1.val < 3 then -169744 else if s.1.val == 6 then 174688 else 0) +
  (if s.2.val == 2 then 448 else 0)
def terminalAt (delta : Int) : Nat :=
  finalCount ((18185380033,(5420089920+delta).toNat)::(pairs.drop 1)) true
def levels : List Int := [-169744,-169296,0,448,174688,175136]
theorem levels_order :
    (levels.all fun a => levels.all fun b =>
      decide (a ≤ b) == decide (terminalAt a ≤ terminalAt b)) = true := by native_decide
theorem top_agrees : terminalAt 175136 = newM := by native_decide

def cost (a b : Nat) := ((List.range 4).filter (fun k => entry a k != entry b k)).length
def stepCost (p q : State) := min
  (cost (lrow p.1.val) (lrow q.1.val) + cost (srow p.2.val) (srow q.2.val))
  (cost (lrow p.1.val) (srow q.2.val) + cost (srow p.2.val) (lrow q.1.val))
def staysD (p : State) : Prop := p.1.val = 3
instance (p : State) : Decidable (staysD p) := by unfold staysD; infer_instance

-- This statement even admits the two extra incompatible K-pairs, a relaxation
-- that strengthens the lower bound. The realizing paths below are all legal.
theorem cutStep : ∀ a : Fin 7, ∀ b : Fin 4, ∀ c : Fin 7, ∀ d : Fin 4,
    staysD (a,b) → stepCost (a,b) (c,d) ≤ 2 → -169296 < gain (c,d) → staysD (c,d) := by
  native_decide

inductive Route (edge : State → State → Prop) : State → State → Prop
  | refl (x) : Route edge x x
  | snoc {x y z} : Route edge x y → edge y z → Route edge x z

theorem cutInvariant {p q : State} (h : Route (fun a b => stepCost a b ≤ 2 ∧ -169296 < gain b) p q) :
    staysD p → staysD q := by
  induction h with
  | refl => exact id
  | @snoc y z _ e ih =>
    intro hp
    exact cutStep y.1 y.2 z.1 z.2 (ih hp) e.1 e.2

def src : State := (3,3)
def dst : State := (6,2)
theorem cannot_avoid_dip :
    ¬ Route (fun a b => stepCost a b ≤ 2 ∧ -169296 < gain b) src dst := by
  intro h
  have bad := cutInvariant h (by decide : staysD src)
  exact (by decide : ¬ staysD dst) bad

-- Translate the cut invariant back to monotone changes of the true terminal integer.
theorem aboveStart : ∀ a : Fin 7, ∀ b : Fin 4,
    terminalAt 0 ≤ terminalAt (gain (a,b)) → -169296 < gain (a,b) := by native_decide

theorem terminalInvariant {p q : State}
    (h : Route (fun a b => stepCost a b ≤ 2 ∧ terminalAt (gain a) ≤ terminalAt (gain b)) p q) :
    (staysD p ∧ terminalAt 0 ≤ terminalAt (gain p)) →
    (staysD q ∧ terminalAt 0 ≤ terminalAt (gain q)) := by
  induction h with
  | refl => exact id
  | @snoc y z _ e ih =>
    intro hp
    obtain ⟨hy, hs⟩ := ih hp
    have hz := Nat.le_trans hs e.2
    exact ⟨cutStep y.1 y.2 z.1 z.2 hy e.1 (aboveStart z.1 z.2 hz), hz⟩

theorem no_terminal_nondecreasing_route_at_two :
    ¬ Route (fun a b => stepCost a b ≤ 2 ∧ terminalAt (gain a) ≤ terminalAt (gain b)) src dst := by
  intro h
  have h0 : gain src = 0 := by decide
  have bad := terminalInvariant h ⟨(by decide : staysD src), (by rw [h0]; exact Nat.le_refl _)⟩
  exact (by decide : ¬ staysD dst) bad.1

def legal (p : State) : Bool := p.1.val != 6 || p.2.val == 1 || p.2.val == 2
def pathOK (cap : Nat) (floor : Int) (monotone : Bool) : List State → Bool
  | [] => false
  | [p] => legal p && decide (floor ≤ gain p)
  | a::b::xs => legal a && decide (floor ≤ gain a) && decide (stepCost a b ≤ cap) &&
      (!monotone || decide (gain a ≤ gain b)) && pathOK cap floor monotone (b::xs)
theorem witnesses :
    pathOK 3 0 true [src,(4,3),dst] = true ∧
    pathOK 1 (-169296) false [src,(3,1),(3,2),(2,2),(1,2),(4,2),dst] = true := by native_decide
end Barrier
