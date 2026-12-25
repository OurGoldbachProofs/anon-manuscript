import TwistCompatibility.Elliptic.Obstructions

namespace TwistCompatibility.Elliptic.Descent
open TwistCompatibility.Genus2.Curves (rank)

/-- Dilation by inserting a zero between adjacent bits, matching the
two interleaved coordinates of each global source. -/
def spread : Nat → Nat → Nat
  | 0, _ => 0
  | k+1,x => x % 2 + 4 * spread k (x/2)

def symbolRows (n w : Nat) : List Nat :=
  [spread n w,2*spread n w]

def unsignedResidue (l : Nat) : Nat :=
  let u := 2*(l%4)+1
  if l < 4 then u else 8-u

def oldWord (l z : Nat) : Nat :=
  let r := unsignedResidue l
  (if r%4 == 1 then 0 else 1) + 2*((if r == 1 || r == 7 then 0 else 1)+2*z)

def jointRows (c : Curve) (l z : Nat) := symbolRows (src c).length (oldWord l z)

def rowCheck (c : Curve) (l z : Nat) : Bool :=
  let r := rows c l z
  let ext := jointRows c l z ++ r
  ext.all (fun x => x < 2^dim c) && rank ext == rank r

set_option maxRecDepth 4000
set_option maxHeartbeats 3500000

theorem row_certificate :
    [pairA,pairB].all (fun c => labels.all (fun l => (choices c).all (rowCheck c l))) = true := by
  decide +kernel

end TwistCompatibility.Elliptic.Descent
