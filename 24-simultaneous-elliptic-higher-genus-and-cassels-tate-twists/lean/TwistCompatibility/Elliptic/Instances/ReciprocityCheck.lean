import TwistCompatibility.Elliptic.Instances.UnitRows
import TwistCompatibility.Elliptic.Instances.ModelCheck

namespace TwistCompatibility.Elliptic.Descent
open TwistCompatibility.Genus2.Curves (rank)

/-- The sign correction uses the signed residue of the twist modulo four. -/
def exchange (l p r : Nat) := if p%4 == 3 && l%2 == 1 then 1-r else r

def reversedWord (l : Nat) : List Nat → Nat → Nat
  | [],_ => 0
  | p::ps,z => exchange l p (z%2) + 2*reversedWord l ps (z/2)

def correctedRows (c : Curve) (l z : Nat) :=
  symbolRows (src c).length (oldWord l (reversedWord l c.ps z))

def forcedCheck (c : Curve) (l z : Nat) : Bool :=
  let r := rows c l z
  let ext := correctedRows c l z ++ r
  ext.all (fun x => x < 2^dim c) && rank ext == rank r

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem corrected_certificate :
    (examples ++ [starA,starB]).all (fun c =>
      labels.all (fun l => (choices c).all (forcedCheck c l))) = true := by
  decide +kernel

end TwistCompatibility.Elliptic.Descent
