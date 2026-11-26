import C7.Prior
import C7.WordRules

namespace C7.Rebracket
set_option maxRecDepth 100000

/-- Which parities can be realized by neighborhood hits in this block? -/
structure Flags where
  even : Bool
  odd : Bool
deriving DecidableEq

def joinFlags (x y : Flags) : Flags :=
  ⟨(x.even && y.even) || (x.odd && y.odd),
   (x.even && y.odd) || (x.odd && y.even)⟩

theorem flags_assoc (a b c : Flags) :
    joinFlags (joinFlags a b) c = joinFlags a (joinFlags b c) := by
  obtain ⟨p,q⟩ := a; obtain ⟨r,s⟩ := b; obtain ⟨u,v⟩ := c
  cases p <;> cases q <;> cases r <;> cases s <;> cases u <;> cases v <;> rfl

theorem flags_comm (a b : Flags) : joinFlags a b = joinFlags b a := by
  obtain ⟨p,q⟩ := a; obtain ⟨r,s⟩ := b
  cases p <;> cases q <;> cases r <;> cases s <;> rfl

/-- Counts for no hit, even alone, odd alone, and both. -/
structure Counts where
  a : Int
  b : Int
  c : Int
  d : Int
deriving Inhabited

def merge (x y : Counts) : Counts :=
  ⟨x.a*(y.a+y.b+y.c+y.d)+(x.b+x.c+x.d)*y.a,
   x.b*y.b+x.c*y.c, x.b*y.c+x.c*y.b,
   x.d*(y.b+y.c+y.d)+(x.b+x.c)*y.d⟩

inductive Mode | total | nonempty | singleton | signed
def weight : Mode → Counts → Int
  | .total, x => x.a+x.b+x.c+x.d
  | .nonempty, x => x.b+x.c+x.d
  | .singleton, x => x.b+x.c
  | .signed, x => x.b-x.c

theorem multiplicative (m : Mode) (x y : Counts) :
    weight m (merge x y) = weight m x * weight m y := by
  cases m <;> simp only [weight,merge,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub] <;> omega

theorem outside_formula (x : Counts) :
    2*(x.a+x.c) = 2*(weight .total x-weight .nonempty x)+weight .singleton x-weight .signed x := by
  simp only [weight]; omega

abbrev Scalar := List Int
def gaoBlocks (x y : Scalar) : Scalar :=
  [x[0]!*y[0]!+x[2]!*y[5]!+x[3]!*y[6]!+x[5]!*y[3]!+x[6]!*y[2]!,
   x[1]!*y[4]!+x[4]!*y[1]!, x[2]!*y[4]!+x[4]!*y[3]!, x[3]!*y[4]!+x[4]!*y[2]!,
   x[4]!*y[4]!+x[5]!*y[5]!+x[5]!*y[6]!+x[6]!*y[5]!+x[6]!*y[6]!,
   x[5]!*y[4]!+x[4]!*y[6]!, x[6]!*y[4]!+x[4]!*y[5]!]

inductive Tree | leaf (i : Nat) | pair (l r : Tree)
def eval (leaves : List (List Counts)) (m : Mode) : Tree → Scalar
  | .leaf i => leaves[i]!.map (weight m)
  | .pair l r => gaoBlocks (eval leaves m l) (eval leaves m r)
def mainCount (leaves : List (List Counts)) (t : Tree) (m : Mode) : Int :=
  let x := eval leaves m t
  x[0]!+x[1]!
def side (leaves : List (List Counts)) (t : Tree) : Nat × Nat :=
  let f := mainCount leaves t
  ((f .total).toNat, (f .total-f .nonempty+(f .singleton-f .signed)/2).toNat)
def atom5 : List Counts := [⟨0, 320, 39, 0⟩, ⟨0, 2, 6, 0⟩, ⟨0, 2, 6, 0⟩, ⟨0, 2, 6, 0⟩, ⟨0, 206, 0, 116⟩, ⟨0, 2, 0, 24⟩, ⟨0, 2, 0, 17⟩]
def atom10 : List Counts := [⟨0, 103937, 25008, 656⟩, ⟨0, 824, 2472, 1856⟩, ⟨0, 824, 2472, 1856⟩, ⟨0, 824, 2472, 1856⟩, ⟨0, 42452, 0, 63257⟩, ⟨0, 824, 0, 13666⟩, ⟨0, 824, 0, 13666⟩]
def atom15X : List Counts := [⟨0, 34241744, 12075879, 672816⟩, ⟨0, 254648, 763944, 1486024⟩, ⟨0, 254648, 763944, 1486024⟩, ⟨0, 254648, 763944, 1486024⟩, ⟨0, 8751712, 1232, 26522314⟩, ⟨0, 254648, 1148, 6448019⟩, ⟨0, 254648, 1148, 7198874⟩]
def fs0 := [atom15X, atom5, atom5, atom5, atom5]
def t0 : Tree := (.pair (.leaf 0) (.pair (.pair (.leaf 1) (.leaf 2)) (.pair (.leaf 3) (.leaf 4))))
def fs1 := [atom15X, atom5, atom5]
def t1 : Tree := (.pair (.leaf 0) (.pair (.leaf 1) (.leaf 2)))
def fs2 := [atom15X, atom15X, atom15X]
def t2 : Tree := (.pair (.pair (.leaf 0) (.leaf 1)) (.leaf 2))
def fs3 := [atom15X, atom5, atom5, atom10, atom10]
def t3 : Tree := (.pair (.pair (.leaf 3) (.leaf 4)) (.pair (.leaf 0) (.pair (.leaf 1) (.leaf 2))))
def countsOK : Bool := decide (side fs0 t0 = (902583974572679503,319754406228821991)) &&
  decide (side fs1 t1 = (6682034753199,2168034218823)) &&
  decide (side fs2 t2 = (121947917749163375722991,44457037740952884957687)) &&
  decide (side fs3 t3 = (121948921004564910035951,44462880409319216709031))
theorem verified_side_counts : countsOK = true := by native_decide
def certifiedM : Nat := 7634774521374347027664440195543899412495636314009168298109168489932555920196409974399214937211454919820627709654697328331279628943928373842720476879311860496928411513231107574590160758345914050572035788575644357276632856433785660798592116349283407140222599330754797580101929403357615805030097989679640714898088065259562977311403444404337542452369281
def renew (b : Book) (p : Nat × Nat) : Book :=
  {b with jH := p.1, qH := p.2, jV := p.1, qV := p.2}

def output : Seven :=
  let g0 := het Prior.l0 base (renew Prior.o0[0]! (side fs0 t0))
  let g1 := het Prior.l1 base (renew Prior.o1[0]! (side fs1 t1))
  let g2 := het Prior.l2 g1 (renew Prior.o2[0]! (side fs2 t2))
  let g4 := swap (Prior.gao (swap base) base)
  let g5 := het Prior.l3 g4 (renew Prior.o3[0]! (side fs3 t3))
  fromRule (phi g0) (phi g2) (phi (swap g5))

theorem witness_size : sumWords codeWords output output output output = (certifiedM : Int) := by
  native_decide

theorem beats_roehrig : Prior.publishedM < certifiedM := by decide

theorem strict_decimal :
    3258839229186336776^680 < certifiedM*10^(18*680) ∧
    certifiedM*10^(18*680) < 3258839229186336777^680 := by native_decide

/-- Deposited 700-coordinate comparator, Zenodo 24517880. -/
def inanM : Nat := 139373965073705544875900723233795809210313947401426444544494305544935531023629414889076915681802791451849462808609899263808253180883065696604741677354638518866625449469107758401453290320032799613293055221963108967701230969191056332959016155403418499878790099505931828803969843246171656699266368939406197633834905443255116532353781687201084521992199358547693121

theorem inan_larger : certifiedM^35 < inanM^34 := by native_decide

def inan680 : Nat := 7635995515059734308373800744655492080859225579057105398717159104913179622630899056689910914622228796919042222641321813621843960716519610984233530435397298663530200120687420051404365423930989447140578471516320210391965170762224512929763727555810517056740261892915369451686510986587448611905650941373676250168283154823514452791817907598905903839625089

theorem inan680_larger : certifiedM < inan680 := by decide

end C7.Rebracket
