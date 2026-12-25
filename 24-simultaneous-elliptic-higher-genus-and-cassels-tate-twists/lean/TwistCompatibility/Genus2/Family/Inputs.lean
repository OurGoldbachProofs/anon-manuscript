import TwistCompatibility.Genus2.Curves.Validation

namespace TwistCompatibility.Genus2.Curves.Pullback

def places (ps : List Nat) : List Nat := 0 :: 2 :: ps
def sources (ps : List Nat) : List Int := -1 :: 2 :: ps.map Int.ofNat

def prepared (E : Curve) (ps : List Nat) : Bool :=
  (places ps).all fun p =>
    (places E.old).contains p && (sources ps).all fun a => scalar p a < codes p

def complete (E : Curve) : Bool :=
  prepared E E.old && prepared E E.active &&
    (places E.old).all fun p => (1 :: 2 :: E.old).all fun q =>
      scalar p q < codes p && scalar p (-(q : Int)) < codes p

theorem inputs :
    complete CurveH.model = true ∧ complete CurveG.model = true ∧
    complete CurveD.model = true ∧ complete CurveF.model = true := by decide +kernel

def binaryKey (ps : List Nat) (z p : Nat) : Nat :=
  if p == 0 then z &&& 1 else if p == 2 then (z >>> 1) &&& 3
  else (z >>> (3 + ps.idxOf p)) &&& 1

end TwistCompatibility.Genus2.Curves.Pullback
