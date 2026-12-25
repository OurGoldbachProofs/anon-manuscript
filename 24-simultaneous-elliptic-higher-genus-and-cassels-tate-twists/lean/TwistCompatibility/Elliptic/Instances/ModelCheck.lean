import TwistCompatibility.Elliptic.Boundary.Profiles
import TwistCompatibility.Elliptic.Sharp
import TwistCompatibility.Elliptic.Obstructions

namespace TwistCompatibility.Elliptic.Descent

structure Model where
  curve : Curve
  index : Nat
  shift : Nat

/-- The low two bits record multiplication of the odd unit by the odd
part of K. The next bit reverses the real sign when K is negative. -/
def models : List Model :=
  [⟨first,72,0⟩,⟨second,88,7⟩,⟨third,4,2⟩,⟨fourth,56,0⟩,
   ⟨starA,0,0⟩,⟨starB,16,0⟩,⟨pairA,0,0⟩,⟨pairB,0,0⟩]

def realCode (c : Curve) (l : Nat) :=
  let s : Int := if l < 4 then 1 else -1
  let r := realRow (s*c.H) (s*c.K)
  if r == 1 then 128 else if r == 2 then 64 else 192

def boundaryGenerators (c : Curve) (l : Nat) : List Nat :=
  let u : Int := Int.ofNat (2*(l%4)+1)
  realCode c l :: dyadic (u*c.H) (u*c.K)

def actualCodes (c : Curve) (l : Nat) :=
  (boundaryGenerators c l).foldr Boundary.adjoin [0]

def modelCodes (m : Model) (l : Nat) :=
  (Boundary.profile m.index)[l ^^^ m.shift]?.getD []

def columnCode (a : Int) (i : Nat) : Nat :=
  if i == 0 then sc 2 a + (if a < 0 then 64 else 0)
  else 8 * sc 2 a + (if a < 0 then 128 else 0)

def rowProj (xs : List Int) (w : Nat) : Nat :=
  xs.foldr (fun a y =>
    (Boundary.ox w (columnCode a 0)).toNat +
    2*(Boundary.ox w (columnCode a 1)).toNat + 4*y) 0

def sameCodes (s t : List Nat) :=
  s.all (fun x => t.contains x) && t.all (fun x => s.contains x)

def matchAt (m : Model) (l : Nat) :=
  sameCodes (actualCodes m.curve l) (modelCodes m l) &&
  boundaryRows m.curve l == (boundaryGenerators m.curve l).map (rowProj (src m.curve))

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem model_check : models.all (fun m => m.index < 112 && m.shift < 8 &&
    labels.all (matchAt m)) = true := by
  decide +kernel

end TwistCompatibility.Elliptic.Descent
