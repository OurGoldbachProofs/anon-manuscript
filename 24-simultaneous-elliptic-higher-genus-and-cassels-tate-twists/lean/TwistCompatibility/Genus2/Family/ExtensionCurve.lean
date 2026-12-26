import TwistCompatibility.Genus2.Family.AddedPlace
import TwistCompatibility.Genus2.Family.PencilRows

namespace TwistCompatibility.Genus2.Curves.CurveF.Triple

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def curve : Curve :=
  {model with lead := 47 * model.lead, active := model.active ++ [47], old := model.old ++ [47]}

/-- Multiplying the old twist representative by 47 scales the cleared RHS by 47². -/
def liftChart (c : Chart) : Chart :=
  {c with d := 47*c.d, pts := c.pts.map fun w =>
    {w with a := 47*w.a, c := 47*w.c, k := 47^2*w.k}}

/-- The xor permutation puts the new representatives in square-class order. -/
def table : List Chart :=
  (Pullback.places model.old).flatMap (fun p =>
    (List.range (codes p)).flatMap fun i =>
      (charts.filter fun c => c.p == p && scalar p c.d == (i ^^^ scalar p 47)).map liftChart) ++
  [AddedPlace.roots curve 1 47, AddedPlace.roots curve 5 47,
   ⟨47,47,
    [⟨2,1,705,47,30,-28815⟩,⟨6,1,188,47,8,316912⟩,
     ⟨8,1,1081,47,46,992833⟩,⟨13,1,705,47,30,3694905⟩], [1,2,4,8]⟩,
   ⟨47,235,
    [⟨3,1,517,47,22,-200843⟩,⟨5,1,329,47,14,573433⟩,
     ⟨7,1,517,47,22,3054157⟩,⟨11,1,705,47,30,12691725⟩], [1,2,4,8]⟩]

theorem local_checks :
    curve.lead = 20398 ∧ curve.old = [3,7,31,47] ∧
    cover curve table = true ∧
    table.all (fun c => (Pullback.places curve.old).contains c.p &&
      AddedPlace.basisCheck curve c) = true ∧ Pullback.complete curve = true := by
  decide +kernel

def baseSeven : List Nat := [12,2,0,12]
def baseFortySeven : List Nat := [13,12,14,2]
def nilFortySeven : List Nat := [0,0,0,0]

theorem endpoint_checks :
    Pencil.endpoints table 7 baseSeven nil7 = true ∧
    Pencil.endpoints table 31 base31 nil31 = true ∧
    Pencil.endpoints table 47 baseFortySeven nilFortySeven = true ∧
    rank (localRows table 3 0 ++ localRows table 3 1) = 6 := by
  decide +kernel

def binaryValues : List Nat := [
  8,6,4,4,4,4,6,4,6,6,4,4,4,4,4,4,
  4,2,2,2,2,2,6,4,2,2,2,2,2,2,4,4,
  4,6,2,4,4,4,2,4,4,6,2,4,4,4,2,4,
  2,2,4,4,4,4,4,4,2,2,4,4,4,4,4,4,
  4,4,2,2,4,4,2,2,4,4,2,2,4,4,2,2,
  4,2,2,2,2,2,6,4,2,2,2,2,2,2,4,4,
  4,6,2,4,4,4,2,4,4,6,2,4,4,4,2,4,
  4,4,4,4,4,4,6,6,4,6,4,4,4,4,6,8]

theorem census_check :
    ((List.range 128).all fun z =>
      let m := binaryRows curve table z
      m.length == 24 && bounded 24 m) = true ∧
    census curve table = binaryValues := by decide +kernel

theorem old_check :
    ((2 :: curve.old).all fun p =>
      wholeCheck curve table p && wholeCheck curve table (-(p:Int))) = true ∧
    exceptions curve table = [4,3,3,4,2,4,3,4,4,4] := by decide +kernel

theorem two_check :
    AddedPlace.rankCheck curve table (5*17) [5,17] 0 = true := by decide +kernel

end TwistCompatibility.Genus2.Curves.CurveF.Triple
