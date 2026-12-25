import TwistCompatibility.Elliptic.Descent

namespace TwistCompatibility.Elliptic.Descent
open TwistCompatibility.Genus2.Curves (rank)

def shared : List Nat := [17,137,937]
def pairSupport : List Nat := [17,89,257,2297]

def starA : Curve := ⟨(17*137*937)*(17*137*937+1),17*137*937,shared ++ [1091137]⟩
def starB : Curve := ⟨8*41*(17*137*937)^2,41*(17*137*937),shared ++ [41,17458183]⟩
def pairA : Curve := ⟨2*17*89*257*2297,17*89*257*2297,pairSupport⟩
def pairB : Curve := ⟨313*pairA.H,313*pairA.K,pairSupport ++ [313]⟩

def zeroCount (k z : Nat) := ((List.range k).filter (fun i => !z.testBit i)).length

def boundCheck (c : Curve) (k : Nat) (flip : Bool) :=
  (choices c).all fun z =>
    let n := zeroCount k z
    let free := if flip then 2*(k-n) else 2*n
    let cost := if flip then 2 else 0
    labels.all fun l => free ≤ score c l z + cost

def oldPrimes := [2,17,41,137,937,1091137,17458183]

def twist (c : Curve) (q : Nat) (neg : Bool) : Curve :=
  let d : Int := if neg then -(q : Int) else q
  let a := if c.H % q == 0 && c.K % q == 0 then d^2 else 1
  let h := d*c.H/a
  let k := d*c.K/a
  ⟨h,k,(if q == 2 || c.ps.contains q then c.ps else q::c.ps).filter
    (fun p => (h*k*(h-k)) % p == 0)⟩

def fullRows (c : Curve) :=
  realRow c.H c.K :: ((dyadic c.H c.K).map (project c 2) ++
    c.ps.flatMap (fun p => (odd p c.H c.K).map (project c p)))

def fullCheck (c : Curve) :=
  isotropic 2 (dyadic c.H c.K) && (c.ps.all fun p => isotropic p (odd p c.H c.K)) &&
  (fullRows c).all (· < 2^dim c) && rank (fullRows c) + 2 ≤ dim c

def exceptional (c : Curve) (q : Nat) (neg : Bool) :=
  let t := twist c q neg
  dim t - (rank (fullRows t) + 2)

def exceptionalPair (q : Nat) (neg : Bool) :=
  (exceptional starA q neg, exceptional starB q neg)

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem constants :
    (17*137*937 : Nat) = 2182273 ∧ 2182273+1 = 2*1091137 ∧ 8*2182273-1 = 17458183 ∧
    starA.H-starA.K = 2182273^2 ∧ starB.H-starB.K = 41*2182273*17458183 := by
  decide +kernel

theorem odd_symbols :
    [(shared,41),(pairSupport,313)].all (fun t =>
      t.2 % 8 == 1 && t.1.all fun p => p % 8 == 1 && sc p t.2 == 1 &&
        t.1.all fun q => q == p || sc p q == 0) = true ∧
    shared.all (fun p => sc 1091137 p == 0 && sc 17458183 p == 0) = true := by
  decide +kernel

theorem old_dimensions :
    [starA,starB,pairA,pairB].all valid = true := by decide +kernel

theorem old_rows :
    oldPrimes.all (fun q => [false,true].all fun b =>
      [starA,starB].all fun c => fullCheck (twist c q b)) = true := by decide +kernel

theorem old_scores :
    oldPrimes.map (fun q => (exceptionalPair q false,exceptionalPair q true)) =
    [((7,2),(7,2)),((6,1),(6,1)),((3,6),(3,6)),((6,1),(6,1)),((6,1),(6,1)),
     ((8,3),(8,3)),((8,1),(8,0))] := by decide +kernel

end TwistCompatibility.Elliptic.Descent
