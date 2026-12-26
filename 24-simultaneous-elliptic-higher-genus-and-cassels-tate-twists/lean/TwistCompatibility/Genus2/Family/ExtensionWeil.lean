import TwistCompatibility.Genus2.Curves.Checks

namespace TwistCompatibility.Genus2.Curves.Extension.Weil

/-- Upper triangular bits in lexicographic order, reflected to the lower half. -/
def background (x : Nat) : List Nat :=
  [x &&& 15,
   (x >>> 1 &&& 1) ||| (x >>> 3 &&& 14),
   (x >>> 2 &&& 1) ||| (x >>> 4 &&& 2) ||| (x >>> 5 &&& 12),
   (x >>> 3 &&& 1) ||| (x >>> 5 &&& 2) ||| (x >>> 6 &&& 12)]

def identity : List Nat := [1,2,4,8]
def alternating : List Nat := identity.map weil
def onePair : List Nat := [2,1,4,8]
def twoPairs : List Nat := [2,1,8,4]
def deltas : List (List Nat) := [identity,alternating,onePair,twoPairs]

def nil (d : List Nat) := identity.zipWith (· ^^^ ·) d
def atOne (d m : List Nat) := m.zipWith (· ^^^ ·) (d.map weil)

/-- For Δ=I+N the value H + ωJ + ω²JN is H + JN + ωJΔ. -/
def atOmega (d m : List Nat) :=
  (atOne (nil d) m).zipWith (fun x y => x + (y <<< 4)) (d.map weil)

def duality (d : List Nat) : Bool :=
  let a := d.map weil
  d.length == 4 && bounded 4 d && (nil d).all (fun x => lin (nil d) x == 0) &&
    (List.range 4).all fun i => (List.range 4).all fun j =>
      a[i]!.testBit j == a[j]!.testBit i

def allBackgrounds := (List.range 1024).map background

def singular (d m : List Nat) := rank m < 4 && rank (atOne d m) < 4

def counts (d : List Nat) : Nat × Nat :=
  let both := allBackgrounds.filter (singular d)
  (both.length,both.countP fun m => rankFour 4 (atOmega d m) == 8)

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

theorem four_deltas :
    deltas.all duality = true ∧ alternating = [14,13,11,7] := by decide +kernel

theorem words_ok :
    allBackgrounds.length = 1024 ∧
    allBackgrounds.all (bounded 4) = true ∧
    deltas.all (fun d => bounded 4 (d.map weil ++ (nil d).map weil)) = true := by
  decide +kernel

theorem identity_count : counts identity = (320,320) := by decide +kernel
theorem alternating_count : counts alternating = (320,160) := by decide +kernel
theorem one_pair_count : counts onePair = (320,160) := by decide +kernel
theorem two_pair_count : counts twoPairs = (320,160) := by decide +kernel

end TwistCompatibility.Genus2.Curves.Extension.Weil
