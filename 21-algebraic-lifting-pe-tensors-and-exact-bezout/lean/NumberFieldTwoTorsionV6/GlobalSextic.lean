import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

namespace NumberFieldTwoTorsionV6.GlobalSextic

/-- Coefficients in descending order. One pseudo-division step subtracts
the shifted divisor, with the two leading coefficients crossed. -/
def difference (a b : Int) : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, [] => a*x :: difference a b xs []
  | x :: xs, y :: ys => (a*x - b*y) :: difference a b xs ys

def pseudo (c : Int) (tail : List Int) : Nat → List Int → List Int
  | 0, f => f
  | _+1, [] => []
  | k+1, a :: f => pseudo c tail k (difference c a f tail)

structure Ratio where
  num : Int
  den : Int

/-- Resultant with exact denominators. The pseudo-remainder is scaled
by the leading coefficient raised to n-m+1. -/
def res : Nat → List Int → List Int → Ratio
  | 0, _, _ => ⟨0,0⟩
  | _+1, _, [] => ⟨0,1⟩
  | _+1, f, [c] => ⟨c ^ (f.length-1),1⟩
  | k+1, f, c :: b :: g =>
    let n := f.length-1
    let m := g.length+1
    let s := n-m+1
    let r := (pseudo c (b :: g) s f).dropWhile (fun x => x == 0)
    let w := res k (c :: b :: g) r
    ⟨(-1 : Int)^(n*m) * c^(n-(r.length-1)) * w.num, c^(s*m) * w.den⟩

def normIs (f v : List Int) (n : Nat) : Bool :=
  let z := res 7 (1 :: f) (v.dropWhile (fun x => x == 0))
  z.den != 0 && z.num.natAbs == n*z.den.natAbs

def discIs (f : List Int) (n : Int) : Bool :=
  let g := (1 :: f).zipWith (fun x y => x*y) [6,5,4,3,2,1]
  let z := res 7 (1 :: f) g
  z.den != 0 && z.num == -n*z.den

def minkowski (d b : Nat) : Bool :=
  (6^6*b)^2 ≤ 720^2*d && 720^2*d < (6^6*(b+1))^2

def trial (p : Nat) : Nat → Bool
  | 0 => true
  | k+1 => p % (k+2) != 0 && trial p k

def testPrime (p k : Nat) : Bool :=
  p ≥ 2 && (k+2)^2 > p && trial p k

def Q : Int := 100000

structure Bounds where
  lo : Int
  hi : Int

def times (a b : Bounds) : Bounds :=
  let x := a.lo*b.lo
  let y := a.lo*b.hi
  let z := a.hi*b.lo
  let w := a.hi*b.hi
  ⟨min (min x y) (min z w), max (max x y) (max z w)⟩

def value (x : Bounds) (v : List Int) : Bounds :=
  let t := v.foldl (fun (s : Bounds × Int) a =>
    let z := times s.1 x
    (Bounds.mk (z.lo+a*s.2) (z.hi+a*s.2), Q*s.2)) (Bounds.mk 0 0,1)
  t.1

def opposite (f : List Int) (r : Int) : Bool :=
  (value ⟨r,r⟩ (1 :: f)).lo * (value ⟨r+1,r+1⟩ (1 :: f)).lo < 0

def signs (ev : Int → Bounds) : List Int → Nat → Bool
  | [], n => n == 0
  | r :: rs, n =>
    let x := ev r
    (if n%2 == 1 then decide (x.hi < 0) else decide (0 < x.lo)) && signs ev rs (n/2)

def combine : List Nat → Nat → Nat
  | [], _ => 0
  | a :: t, n => (if n%2 == 1 then a else 0) ^^^ combine t (n/2)

def full (rows inv : List Nat) : Bool :=
  inv.map (combine rows) == [1,2,4,8,16,32]

def realCert (f roots : List Int) (units : List (List Int × Nat)) (inv : List Nat) : Bool :=
  roots.all (opposite f) &&
  units.all (fun u => normIs f u.1 1 &&
    signs (fun r => value ⟨r,r+1⟩ u.1) roots u.2) &&
  normIs f [1,0] 2 && signs (fun r => ⟨r,r+1⟩) roots 7 &&
  full (units.map Prod.snd ++ [7]) inv

def timesRoot (f : List Int) : List Int → List Int
  | [] => []
  | x :: xs => difference 1 x (xs ++ [0]) f

/-- Test the valuation of a vector of length six by the distinct residues
of its coefficient valuations modulo the ramification index. -/
def deep (d : List Int) (t : Nat) : Bool :=
  (d.zip [5,4,3,2,1,0]).all (fun z => z.1.natAbs % 2^((t-z.2+5)/6) == 0)

def defect (f u : List Int) (t : Nat) : Bool :=
  let s := f.map (fun c => -c / 2)
  let sq := u.foldl (fun v c => difference 1 (-c) (timesRoot f v) u) [0,0,0,0,0,0]
  let d := difference 1 1 s sq
  f.length == 6 && u.length == 6 && f.all (fun c => c % 2 == 0) &&
  f.reverse.head? == some (-2) && normIs f s 1 && deep d t && !(deep d (t+1))

def first : List Int := [4,-4,-20,6,8,-2]
def second : List Int := [0,-14,20,8,-16,-2]
def third : List Int := [0,-16,24,4,-8,-2]
def composite : List Int := [2,-21,-30,98,64,-71]

theorem discriminants :
    discIs first (2^11*19*1277) ∧ discIs second (2^11*24659) ∧
    discIs third (2^11*137*1129) ∧
    discIs composite (6887^2*49^2*24^3) := by decide +kernel

theorem odd_factors :
    testPrime 19 3 ∧ testPrime 1277 34 ∧ testPrime 24659 156 ∧
    testPrime 137 10 ∧ testPrime 1129 32 := by decide +kernel

theorem class_bounds :
    minkowski (2^11*19*1277) 108 ∧ minkowski (2^11*24659) 109 ∧
    minkowski (2^11*137*1129) 274 ∧ minkowski (49^2*24^3) 88 := by decide +kernel

theorem local_units :
    defect first [0,0,0,0,1,1] 7 ∧ defect second [0,1,0,1,0,1] 9 ∧
    defect third [1,1,0,0,0,1] 11 := by decide +kernel

theorem first_signs :
    realCert first [-314925,-304876,-66506,24286,65688,196330]
      [([0,0,0,0,0,-1],63),
       ([0,0,0,0,-1,-3],60),
       ([0,0,-1,-2,3,-1],62),
       ([0,0,-1,-1,6,-1],38),
       ([0,-1,-2,4,2,-1],45)]
      [5,6,35,27,23,45] := by decide +kernel

theorem second_signs :
    realCert second [-424981,-80565,-12014,145043,152084,220430]
      [([0,0,0,0,0,-1],63),
       ([0,0,0,1,2,-5],6),
       ([-1,-2,10,0,-8,-1],39),
       ([0,-1,-1,12,-9,-5],44),
       ([-2,-3,23,-6,-19,-1],35)]
      [34,22,20,56,61,36] := by decide +kernel

theorem third_signs :
    realCert third [-457945,-36732,-30852,78849,191655,255022]
      [([0,0,0,0,0,-1],63),
       ([0,0,1,3,-8,-3],28),
       ([0,-1,-1,14,-12,-5],41),
       ([-1,-1,15,-9,-14,-3],8),
       ([1,0,-16,24,4,-9],39)]
      [60,15,19,8,25,48] := by decide +kernel

structure Cubic where
  a : Int
  b : Int
  c : Int

def cubicSq (x : Cubic) : Cubic :=
  ⟨x.a*x.a + 2*x.b*x.c - x.c*x.c, 2*x.a*x.b + 4*x.b*x.c - x.c*x.c,
   2*x.a*x.c + x.b*x.b - 2*x.b*x.c + 3*x.c*x.c⟩

def cubicN (x : Cubic) : Int :=
  let a := x.a
  let b := x.b
  let c := x.c
  a*((a+2*c)*(a-b+3*c)-(2*b-c)*(b-c)) -
    c*(b*(a-b+3*c)-c*(2*b-c)) + (b-c)*(b*(b-c)-c*(a+2*c))

def tensorN (x y : Cubic) : Int :=
  let v := cubicSq x
  let w := cubicSq y
  cubicN ⟨v.a-6*w.a, v.b-6*w.b, v.c-6*w.c⟩

def cubeAt (x : Cubic) (r : Int) : Bounds := value ⟨r,r+1⟩ [x.c,x.b,x.a]

def tensorAt (x y : Cubic) (r : Int) (s : Bounds) : Bounds :=
  let a := cubeAt x r
  let b := times (cubeAt y r) s
  ⟨Q*a.lo+b.lo, Q*a.hi+b.hi⟩

def six (x y : Cubic) (n : Nat) (norm : Int) : Bool :=
  let s := fun (r : Int) (z : Nat) =>
    let a := tensorAt x y r ⟨-244949,-244948⟩
    let b := tensorAt x y r ⟨244948,244949⟩
    (if z%2 == 1 then decide (a.hi < 0) else decide (a.lo > 0)) &&
    (if (z/2)%2 == 1 then decide (b.hi < 0) else decide (b.lo > 0))
  tensorN x y == norm && s (-180194) n && s (-44505) (n/4) && s 124697 (n/16)

theorem tensor_roots :
    [-180194,-44505,124697].all (opposite [1,-2,-1]) = true ∧
    [-425143,-289454,-120252,64755,200444,369646].all (opposite composite) = true ∧
    (244948 : Int)^2 < 6*Q^2 ∧ 6*Q^2 < (244949 : Int)^2 ∧
    cubicN ⟨-2,2,3⟩ = -49 ∧ 6887 = 71*97 := by decide +kernel

theorem tensor_signs :
    six ⟨-1,0,0⟩ ⟨0,0,0⟩ 63 1 ∧ six ⟨0,1,0⟩ ⟨0,0,0⟩ 15 1 ∧
    six ⟨1,1,0⟩ ⟨0,0,0⟩ 3 1 ∧ six ⟨1,1,1⟩ ⟨1,0,0⟩ 5 1 ∧
    six ⟨1,1,1⟩ ⟨0,0,1⟩ 17 1 ∧ six ⟨-2,0,0⟩ ⟨1,0,0⟩ 21 (-8) ∧
    full [63,15,3,5,17,21] [56,60,48,54,40,43] := by decide +kernel

def quad (x y : Int × Int) : Int × Int :=
  (x.1*y.1 + 6*x.2*y.2, x.1*y.2 + x.2*y.1)

theorem tensor_depth :
    quad (quad (-2,1) (-2,1)) (5,2) = (2,0) ∧ quad (0,1) (0,1) = (6,0) ∧
    quad (1,1) (1,1) = (3+4,2) ∧ min (2*2) (2+1) = 3 := by decide +kernel

def splitBelow : List Nat :=
  (List.range 89).filter fun p => p > 7 && trial p 7 && (p%7 == 1 || p%7 == 6) &&
    (List.range p).any (fun x => x*x%p == 6)

theorem tensor_ideals :
    splitBelow = [29,43,71] ∧
    tensorN ⟨-3,0,0⟩ ⟨1,0,0⟩ = 27 ∧ tensorN ⟨2,-1,0⟩ ⟨0,0,0⟩ = 49 ∧
    tensorN ⟨1,1,0⟩ ⟨1,0,0⟩ = -29 ∧ tensorN ⟨1,1,1⟩ ⟨1,1,0⟩ = 43 ∧
    tensorN ⟨1,1,0⟩ ⟨1,-1,-1⟩ = -71 := by decide +kernel

def divisible (p : Nat) (h v : List Int) : Bool :=
  (pseudo 1 h (v.length-h.length) v).all (fun a => a.natAbs % p == 0)

/-- Each entry gives p, the tail of a monic divisor modulo p, and a
generator whose absolute norm equals the residue field size. -/
def listed (f : List Int) (table : List (Nat × List Int × List Int)) : Bool :=
  table.all fun z =>
    let p := z.1
    let h := z.2.1
    let v := z.2.2
    ([3,5,7,11,13].contains p || testPrime p 15) &&
      divisible p h (1 :: f) && divisible p h v && normIs f v (p^h.length)

theorem first_ideals_1 : listed first
    [(3,[1],[0,1,1,-6,1,1]),
     (5,[2,4],[0,0,0,-1,-2,1]),
     (7,[6],[0,0,0,0,-1,1]),
     (11,[8],[0,0,0,-1,-1,1]),
     (19,[2],[0,-1,-1,6,-1,1]),
     (19,[9],[0,0,-1,-2,4,1]),
     (19,[14],[0,0,-1,-2,4,3]),
     (31,[27],[0,0,0,-1,-4,1]),
     (37,[24],[0,1,1,-7,-1,1]),
     (53,[4],[1,1,-6,1,1,1]),
     (53,[5],[0,1,1,-5,1,1]),
     (59,[21],[0,0,0,-1,-1,7]),
     (61,[5],[0,1,1,-6,-3,1])] := by decide +kernel

theorem first_ideals_2 : listed first
    [(61,[19],[0,0,0,1,3,1]),
     (67,[41],[-1,-1,6,-1,-1,1]),
     (73,[61],[0,0,1,1,-4,1]),
     (79,[14],[0,0,-1,-4,-1,1]),
     (83,[80],[1,1,-6,1,-2,1]),
     (97,[93],[0,0,-1,-3,3,3]),
     (101,[12],[1,2,-5,-5,3,1]),
     (101,[32],[0,1,1,-6,-1,1]),
     (103,[91],[0,0,1,2,-5,1])] := by decide +kernel

theorem second_ideals_1 : listed second
    [(3,[2],[0,0,0,0,-1,1]),
     (11,[1],[0,0,0,0,1,1]),
     (11,[5],[0,0,-1,-3,7,7]),
     (11,[6],[1,2,-11,-3,15,3]),
     (17,[4],[-1,-1,12,-9,-6,1]),
     (19,[11],[1,2,-11,-3,13,5]),
     (19,[13],[0,0,-1,-3,6,3]),
     (37,[18],[0,0,-1,-3,5,3]),
     (37,[26],[0,1,1,-12,8,7]),
     (41,[23],[-1,-1,12,-9,-8,5]),
     (43,[2],[0,1,1,-13,6,13]),
     (47,[5],[1,1,-12,9,5,1]),
     (47,[17],[0,0,-1,-2,9,1])] := by decide +kernel

theorem second_ideals_2 : listed second
    [(67,[56],[2,4,-21,-3,24,5]),
     (79,[73],[-1,-1,13,-6,-13,1]),
     (83,[71],[0,0,-1,-3,7,1]),
     (89,[74],[1,1,-12,8,4,3]),
     (101,[15],[0,0,-1,-3,5,1]),
     (103,[99],[-2,-2,24,-17,-11,1])] := by decide +kernel

theorem third_ideals_1 : listed third
    [(3,[2],[0,0,0,0,-1,1]),
     (3,[1,0,0,1,2],[1,1,-15,9,13,5]),
     (5,[0,3],[0,0,1,2,-12,1]),
     (7,[4],[-1,0,15,-26,6,5]),
     (11,[1,7],[0,1,1,-14,12,7]),
     (13,[3],[-1,1,17,-37,11,7]),
     (13,[10],[-1,0,16,-24,-5,3]),
     (19,[13],[0,0,0,0,3,1]),
     (19,[14],[0,0,-1,-3,9,3]),
     (29,[1],[0,0,0,0,1,1]),
     (29,[25],[0,1,1,-14,11,5]),
     (31,[10],[-1,0,16,-24,-2,3]),
     (43,[7],[-2,1,32,-63,17,11])] := by decide +kernel

theorem third_ideals_2 : listed third
    [(43,[15],[-1,-1,14,-12,-3,1]),
     (43,[24],[1,1,-15,9,15,3]),
     (59,[2],[-2,-1,31,-33,-17,3]),
     (59,[15],[0,0,0,-1,-3,3]),
     (59,[50],[-1,0,15,-26,7,7]),
     (61,[25],[-1,0,15,-26,9,5]),
     (61,[28],[0,0,1,2,-11,7]),
     (61,[37],[-1,1,17,-37,9,7]),
     (79,[52],[-2,-1,30,-35,-6,3]),
     (79,[66],[-1,0,15,-26,8,5]),
     (83,[55],[-1,0,16,-23,1,3]),
     (89,[3],[0,1,2,-11,6,1]),
     (103,[4],[-1,-1,14,-12,-2,3])] := by decide +kernel

theorem third_ideals_3 : listed third
    [(103,[16],[0,0,1,1,-14,11]),
     (127,[12],[-1,0,15,-26,8,3]),
     (127,[86],[-1,0,16,-23,0,3]),
     (131,[69],[-1,0,16,-23,-1,1]),
     (137,[52],[0,2,3,-26,10,7]),
     (139,[61],[-2,1,32,-64,19,13]),
     (149,[116],[-2,1,31,-66,25,15]),
     (157,[96],[-2,1,32,-64,17,11]),
     (163,[111],[0,1,2,-11,-1,1]),
     (167,[94],[0,1,2,-11,4,5]),
     (179,[118],[-1,1,18,-35,-1,5]),
     (181,[44],[0,1,0,-16,23,3]),
     (191,[95],[0,0,0,0,-2,1])] := by decide +kernel

theorem third_ideals_4 : listed third
    [(193,[58],[-1,1,18,-37,-6,23]),
     (193,[91],[0,0,-1,-2,10,3]),
     (211,[154],[0,0,1,3,-7,1]),
     (211,[199],[0,2,4,-24,1,3]),
     (223,[27],[0,0,-2,-6,16,5]),
     (223,[206],[-1,-1,14,-12,-4,5]),
     (227,[61],[1,1,-14,12,7,1]),
     (227,[121],[-1,-1,14,-11,-3,3]),
     (229,[137],[0,1,2,-12,1,1]),
     (233,[178],[-2,0,31,-49,4,9]),
     (257,[72],[0,1,2,-11,0,1]),
     (269,[24],[0,1,2,-12,-1,5])] := by decide +kernel

end NumberFieldTwoTorsionV6.GlobalSextic
