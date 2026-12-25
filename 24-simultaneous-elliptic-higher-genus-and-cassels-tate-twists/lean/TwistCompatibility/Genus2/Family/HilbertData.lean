import TwistCompatibility.Genus2.Curves.Validation

namespace TwistCompatibility.Genus2.Curves.Hilbert

def direction (x j i : Nat) : Bool :=
  x.testBit (4*j+i) ^^ (x.testBit (4*j) ^^ (x.testBit (4*j+1) ^^
    (x.testBit (4*j+2) ^^ x.testBit (4*j+3))))

def coordinate (p x k : Nat) : Bool :=
  let row := direction x
  let i := k%4
  if p == 0 then row 0 i
  else if p == 2 then
    if k/4 == 0 then row 0 i ^^ row 2 i
    else if k/4 == 1 then row 2 i
    else row 0 i ^^ row 1 i
  else if k/4 == 0 then row 1 i
  else if p%4 == 3 then row 0 i ^^ row 1 i else row 0 i

def certified (c : Chart) : Bool :=
  c.rows.all fun x => (List.range (2*half c.p)).all fun k =>
    (dual c.p x).testBit k == coordinate c.p x k

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem chart_coordinates :
    CurveH.charts.all certified = true ∧ CurveG.charts.all certified = true ∧
    CurveD.charts.all certified = true ∧ CurveF.charts.all certified = true := by
  decide +kernel

end TwistCompatibility.Genus2.Curves.Hilbert
