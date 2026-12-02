import Certificate
import FourData

namespace FourMove
open Inan700

abbrev State := Nat × Nat

/-- Convert five base-fourteen digits to the factor representation in BookData. -/
def wordOfRank (rank : Nat) : Nat := Id.run do
  let mut t := rank
  let mut w := 0
  for i in [:5] do
    w := w + ((t % 14) <<< (4*i))
    t := t / 14
  return w

def widthFiveCandidates : List Nat := Id.run do
  let table := masks 5 fixedRows.toArray
  let full := (1 <<< fixedRows.length)-1
  let mut out := #[]
  for rank in [:14^5] do
    let w := wordOfRank rank
    let mut conflicts := full
    for col in [:5] do
      conflicts := conflicts &&& table[col]![(entry w col)]!
    if conflicts == 0 then
      out := out.push w
  return out.toList

def rowSeparated (a b : Nat) : Bool :=
  (List.range 5).any (fun col => ! closeTable[entry a col]![entry b col]!)

def states : List State := Id.run do
  let rows := widthFiveCandidates.toArray
  let mut out := #[]
  for i in [:rows.size] do
    for j in [i+1:rows.size] do
      let a := rows[i]!; let b := rows[j]!
      if rowSeparated a b then
        out := out.push (a,b)
  return out.toList

def rowProfile (w : Nat) : Nat × Nat :=
  let flags := (List.range 5).foldl (fun f col => mulFlags f stats[entry w col]!)
    (⟨0,1,0,0⟩ : Flags)
  (flags.mass, flags.empty + flags.odd)

def jq (s : State) : Nat × Nat :=
  let a := rowProfile s.1; let b := rowProfile s.2
  (fixedCount.1 + a.1 + b.1, fixedCount.2 + a.2 + b.2)

def score (s : State) : Nat :=
  finalCount (frozenBooks.set 1 (jq s)) true

def hamming (a b : Nat) : Nat :=
  ((List.range 5).filter (fun col => entry a col != entry b col)).length

def cost (a b : State) : Nat :=
  min (hamming a.1 b.1 + hamming a.2 b.2) (hamming a.1 b.2 + hamming a.2 b.1)

theorem state_counts :
    fixedRows.length = 164 ∧ checkBook 5 fixedRows fixedCount = true ∧
    atoms.size = 14 ∧ widthFiveCandidates.length = 55 ∧ states.length = 585 := by
  native_decide

theorem exact_anchors :
    states.contains source = true ∧ states.contains target = true ∧
    states.contains dip = true ∧ jq source = sourceJq ∧
    jq target = (sourceJq.1, sourceJq.2+3827152) ∧
    jq dip = (sourceJq.1, sourceJq.2-93440) ∧
    score dip = dipScore ∧ score source = sourceScore ∧
    score target = targetScore ∧ dipScore < sourceScore ∧
    sourceScore < targetScore ∧ cost source target = 4 ∧
    cost source dip = 1 ∧ cost dip target = 3 := by
  native_decide

theorem maximum_and_uniqueness :
    states.all (fun s => decide (score s ≤ targetScore ∧
      (score s = targetScore → s = target))) = true := by
  native_decide

theorem cut_verified :
    states.all (fun s => decide ((cost source s ≤ 3 ∧
      dipScore < score s) → s = source)) = true := by
  native_decide

theorem three_above_floor :
    (states.filter (fun s => decide (dipScore < score s))).length = 3 ∧
    states.contains alternate = true ∧ cost source alternate = 4 ∧
    sourceScore < score alternate ∧ score alternate < targetScore := by
  native_decide

theorem no_above_floor_exit {s : State} (hs : s ∈ states)
    (hcap : cost source s ≤ 3) (hfloor : dipScore < score s) : s = source := by
  have hc := List.all_eq_true.mp cut_verified s hs
  exact (of_decide_eq_true hc) ⟨hcap, hfloor⟩

/-- Arbitrary finite cap-three routes staying strictly above the critical score. -/
inductive HighRoute : State → Prop where
  | start : HighRoute source
  | next {s t} : HighRoute s → t ∈ states → cost s t ≤ 3 →
      dipScore < score t → HighRoute t

theorem route_stays_source {s : State} (h : HighRoute s) : s = source := by
  induction h with
  | start => rfl
  | next _ ht hcap hfloor ih =>
    have hc : cost source _ ≤ 3 := ih ▸ hcap
    exact no_above_floor_exit ht hc hfloor

theorem no_cap_three_above_floor : ¬ HighRoute target := by
  intro h
  have same := route_stays_source h
  exact (by decide : target ≠ source) same

end FourMove
