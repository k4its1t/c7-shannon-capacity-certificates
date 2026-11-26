import BookData
namespace Inan700
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def nearCoord (a b : Nat) := a == b || (a+1)%7 == b || (b+1)%7 == a
def near : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, a, b => nearCoord (a%7) (b%7) && near n (a/7) (b/7)
def hits (x : Nat) (s : List Nat) := s.any (near 5 x)
def independent (s : List Nat) := s.all (fun x => x < 7^5 && s.all (fun y => x == y || !near 5 x y))
def distinct : List Nat → Bool
  | [] => true
  | x::xs => !xs.contains x && distinct xs
def asSetEq (a b : List Nat) := a.all b.contains && b.all a.contains

def baseOK : Bool := Id.run do
  let center := privatePairs.map Prod.fst
  let ref := [seedI.filter (fun x => !center.contains x),
    seedX.filter (fun x => !hits x ph && !hits x pv),
    seedX.filter (fun x => hits x pv), seedX.filter (fun x => hits x ph), center, ph, pv]
  return independent seedI && independent seedX && independent ph && independent pv &&
    distinct seedI && distinct seedX && distinct (ph ++ pv) &&
    distinct (privatePairs.bind (fun (a,b) => [a,b])) &&
    seedI.length == 367 && seedX.length == 367 && ph.length == 8 && pv.length == 8 &&
    privatePairs.length == 8 && privatePairs.all (fun (r,q) =>
      seedI.contains r && !seedI.contains q && (seedI.filter (near 5 q)) == [r] &&
      ((ph.contains r && pv.contains q) || (ph.contains q && pv.contains r))) &&
    seedX.all (fun x => !(hits x ph && hits x pv)) &&
    (List.range 7).all (fun i => asSetEq atoms[i]! ref[i]!) &&
    (ref.map List.length == [359,322,19,26,8,8,8])
theorem base_checked : baseOK = true := by native_decide

def sstar (x : Nat) : Nat :=
  x%7 + 7*((9-(x/49)%7)%7) + 49*((x/2401)%7) + 343*((x/7)%7) + 2401*((9-(x/343)%7)%7)

/-- No-hit, even-only, odd-only and both parity flags. -/
structure Flags where
  empty : Nat
  even : Nat
  odd : Nat
  both : Nat
deriving Inhabited

def Flags.mass (f : Flags) := f.empty+f.even+f.odd+f.both
def mulFlags (x y : Flags) : Flags :=
  ⟨x.empty*y.mass+(x.even+x.odd+x.both)*y.empty,
   x.even*y.even+x.odd*y.odd, x.odd*y.even+x.even*y.odd,
   x.both*(y.even+y.odd+y.both)+(x.even+x.odd)*y.both⟩
def frequencies (s : List Nat) : Flags := Id.run do
  let mut a := 0; let mut b := 0; let mut c := 0; let mut d := 0
  for x in s do
    let y := sstar x
    match hits y atoms[1]!, hits y atoms[2]! || hits y atoms[3]! with
    | false, false => a := a+1
    | true, false => b := b+1
    | false, true => c := c+1
    | true, true => d := d+1
  return ⟨a,b,c,d⟩
def stats := atoms.map frequencies
def closeTable := atoms.map (fun s => atoms.map (fun t => s.any (fun x => hits x t)))
def entry (w k : Nat) := (w >>> (4*k)) % 16

/-- For each coordinate and atom, an integer bit mask of words conflicting there. -/
def masks (k : Nat) (words : Array Nat) : Array (Array Nat) := Id.run do
  let mut arr := #[]
  for col in [:k] do
    let mut byAtom := Array.mkArray atoms.size 0
    for j in [:words.size] do
      let a := entry words[j]! col
      byAtom := byAtom.set! a (byAtom[a]! ||| (1 <<< j))
    let conf := closeTable.map (fun row => Id.run do
      let mut m := 0
      for a in [:atoms.size] do
        if row[a]! then m := m ||| byAtom[a]!
      return m)
    arr := arr.push conf
  return arr

def checkBook (k : Nat) (ws : List Nat) (target : Nat × Nat) : Bool := Id.run do
  let w := ws.toArray
  let allBits := (1 <<< w.size)-1
  if !w.all (fun u => u < 16^k && (List.range k).all (fun col => entry u col < atoms.size)) then return false
  let m := masks k w
  let mut j := 0; let mut q := 0
  for i in [:w.size] do
    let mut intersect := allBits
    let mut f : Flags := ⟨0,1,0,0⟩
    for col in [:k] do
      let a := entry w[i]! col
      intersect := intersect &&& m[col]![a]!
      f := mulFlags f stats[a]!
    if intersect != (1 <<< i) then return false
    j := j+f.mass; q := q+f.empty+f.odd
  return (j,q)==target
def allBooks := atoms.all (fun a => independent a && distinct a && !a.isEmpty) &&
  codes.length == widths.length && pairs.length == widths.length &&
  (List.range widths.length).all (fun i => checkBook widths[i]! codes[i]! pairs[i]!)
theorem local_geometry_and_counts : allBooks = true := by native_decide

/-- If every cross-rectangle pair has a separating factor, product words
    from different rectangles are not confusable in all coordinates. -/
theorem product_separation {A U : Type} (nearA : A → A → Prop)
    (member : U → Nat → A → Prop) (k : Nat) (u v : U)
    (sep : ∃ i < k, ∀ x y, member u i x → member v i y → ¬ nearA x y)
    (x y : Nat → A) (hx : ∀ i < k, member u i (x i)) (hy : ∀ i < k, member v i (y i)) :
    ¬ (∀ i < k, nearA (x i) (y i)) := by
  obtain ⟨i,hi,hs⟩ := sep
  intro h
  exact hs _ _ (hx i hi) (hy i hi) (h i hi)

def perp (a b : Nat) : Bool :=
  ([[4,5,6],[2,3,4,5,6],[1,3,5],[1,2,6],[0,1],[0,1,2],[0,1,3]] : List (List Nat))[a]!.contains b
def separated (w z : List Nat) : Bool := (w.zip z).any (fun (a,b) => perp a b)
def pairwiseSeparated : List (List Nat) → Bool
  | [] => true
  | w::ws => ws.all (separated w) && pairwiseSeparated ws
def legal (k : Nat) (w : List Nat) := w.length == k && w.all (fun a => a < 7)
def topOK := topRule.length == 7 && topRule.all (fun ws => ws.all (legal 3) && pairwiseSeparated ws) &&
  (List.range 7).all (fun a => (List.range 7).all (fun b =>
    !perp a b || topRule[a]!.all (fun u => topRule[b]!.all (separated u)))) &&
  topCode.all (legal 4) && pairwiseSeparated topCode
theorem top_separations : topOK = true := by native_decide

structure P where
  a : Nat
  t : Nat
  s : Nat
  o : Nat
  h : Nat
  v : Nat
def swap (p : P) : P := {p with h := p.v, v := p.h}
structure Neutral where
  j : Nat
  o : Nat
  h : Nat
  v : Nat
abbrev Side := Nat × Nat
def aux (p : P) : Neutral := ⟨p.s,p.o,p.h,p.v⟩
def het (l r : P) (n : Neutral) (h v : Side) : P :=
  ⟨(l.a-l.t)*(r.a-r.t)+l.t*r.s+l.s*r.t, l.t*r.o+l.o*r.t,
    n.j*r.o+h.1*r.h+v.1*r.v, n.o*r.o+h.2*r.h+v.2*r.v,
    n.h*r.o+(v.1-v.2)*r.v,n.v*r.o+(h.1-h.2)*r.h⟩
def gao (l r : P) := het l r (aux l) (l.s,l.s-l.o) (l.s,l.s-l.o)
def g5 : P := ⟨367,8,367,322,26,19⟩
def g10 := gao (swap g5) g5
def g15 := gao g10 g5
abbrev Pat := P × Neutral × Side × Side
def jp : Side := (134753,27512)
def x10 : Side := (134689,28980)
def j15 : Side := (49496015,12843063)
def base10 : Pat := (g10,aux g10,jp,x10)
def base15 (edit : Bool) : Pat :=
  (g15, aux (het g10 g5 (aux g10) jp (if edit then jp else x10)), j15, j15)
def usePat (p : Pat) (r : P) := het p.1 r p.2.1 p.2.2.1 p.2.2.2
def nest (p : Pat) (r : P) (jq : Side) : Pat :=
  (gao p.1 r,aux (usePat p r),jq,jq)
def phi (p : P) : List Nat := [p.a-p.t,p.o,p.v,p.h,p.t,p.t,p.t]
def wordSum (ws : List (List Nat)) (vs : List (List Nat)) : Nat :=
  ws.foldl (fun acc w => acc+(w.zip vs).foldl (fun n z => n*z.2[z.1]!) 1) 0
def finalCount (books : List Side) (edit : Bool) : Nat := Id.run do
  let k4 := books[0]!; let k5 := books[1]!; let k6 := books[2]!; let k7 := books[3]!; let k9 := books[4]!
  let sg := swap g5; let sg10 := swap g10
  let a4 := nest (base15 edit) g5 k4
  let a7 := nest (nest (nest a4 sg k5) g5 k6) sg k7
  let a := swap (usePat a7 sg)
  let b4 := nest (base15 false) g5 k4
  let b6 := nest (nest b4 g5 k5) g5 k6
  let ix := swap (usePat b6 g5)
  let b9 := nest (nest (nest base10 sg10 k4) sg10 k6) (swap g15) k9
  let b := swap (usePat b9 ix)
  let c9 := nest (nest b6 g5 k7) sg10 k9
  let c := swap (usePat c9 sg10)
  let vec := topRule.map (fun terms => wordSum terms [phi a,phi b,phi c])
  return wordSum topCode [vec,vec,vec,vec]

theorem original_integer : finalCount oldPairs false = pubM := by native_decide
theorem new_integer : finalCount pairs true = newM := by native_decide
theorem strictly_better : pubM < newM := by decide
theorem strict_root_interval :
  3258840600867091819^700 < newM*10^(18*700) ∧
  newM*10^(18*700) < 3258840600867091820^700 := by native_decide
theorem beats_previous_paired : 139374349610285690627587828683125392604798243554687873676632198381346859066744910187112037045454564592793759247943916323409986575757455078461131076583697199227421614779608508898386195598963788996954489079931394932348702432534722301255994061567692738522788348333439007179362588686748792949026550517075190158201349261542050275053036058923732319533823767723429441 < newM := by decide
end Inan700
