import TwistCompatibility.Genus2.Family.HilbertData
import TwistCompatibility.Genus2.Family.PointInputs
import TwistCompatibility.Genus2.Family.Inputs
import TwistCompatibility.Genus2.Curves.Margins

namespace TwistCompatibility.Genus2.Curves.AddedPlace

open Pullback

/-- The four rational branch points give the ramified generators at a new prime. -/
def roots (E : Curve) (d : Int) (p : Nat) : Chart :=
  let w := (E.roots.take 4).map fun x => (⟨x,1,0,0,1,0⟩ : Point)
  ⟨p, d, w, w.map fun a => pack (classes E p d a)⟩

def basisCheck (E : Curve) (c : Chart) : Bool :=
  let p := c.p
  let m := c.rows.map (dual p)
  let n := 2 * half p
  c.valid E && bounded n (generators E c ++ c.rows) && bounded n m && rank m == half p &&
    (m.all fun x => c.rows.all fun y => !(dotBits x y n)) &&
    SquareClass.readable E c && Hilbert.certified c

def rootCheck (E : Curve) (d : Int) (p : Nat) : Bool :=
  let c := roots E d p
  basisCheck E c && CurveH.projectionOK c.rows

/-- Recover the entire old system and append the new places without deleting
either a prime column or a local condition. -/
def localBasisAt (E : Curve) (l : List Chart) (d : Int) (p : Nat) : List Nat :=
  if p ∈ places E.old then localRows l p (scalar p d) else (roots E d p).rows

def equations (E : Curve) (l : List Chart) (d : Int) (s : List Nat) :=
  let ps := E.old ++ s
  (places ps).flatMap fun p => (localBasisAt E l d p).map (project ps p)

def inputCheck (E : Curve) (d : Int) (s : List Nat) : Bool :=
  let ps := E.old ++ s
  ((places ps).all fun p => (sources ps).all fun a => scalar p a < codes p) &&
  ((places E.old).all fun p => scalar p d < codes p) &&
  (s.all fun p => rootCheck E d p)

def rankCheck (E : Curve) (l : List Chart) (d : Int) (s : List Nat) (k : Nat) : Bool :=
  let n := 4*((E.old ++ s).length + 2)
  let M := equations E l d s
  inputCheck E d s && M.length == n && bounded n M && rank M + 4 + k == n

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem D35 : rankCheck CurveD.model CurveD.charts (5*7) [5,7] 0 = true := by
  decide +kernel

theorem F115 : rankCheck CurveF.model CurveF.charts (5*23) [5,23] 0 = true := by
  decide +kernel

theorem G395 : rankCheck CurveG.model CurveG.charts (5*79) [5,79] 0 = true := by
  decide +kernel

theorem G65 : rankCheck CurveG.model CurveG.charts (5*13) [5,13] 1 = true := by
  decide +kernel

theorem H6 : rankCheck CurveH.model CurveH.charts (2*3) [] 1 = true := by
  decide +kernel

end TwistCompatibility.Genus2.Curves.AddedPlace
