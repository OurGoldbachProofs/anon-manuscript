import TwistCompatibility.Genus2.Curves.Validation

namespace TwistCompatibility.Genus2.Curves.SquareClass

def readable (C : Curve) (c : Chart) : Bool :=
  c.pts.all fun w =>
    C.lead * c.d != 0 && w.den != 0 &&
    scalar c.p (C.lead*c.d) < 8 && scalar c.p w.den < 8 &&
    C.roots.all (fun a =>
      let b := w.num - w.den*a
      b == 0 || scalar c.p b < 8)

theorem all_readable :
    CurveH.charts.all (readable CurveH.model) = true ∧
    CurveG.charts.all (readable CurveG.model) = true ∧
    CurveD.charts.all (readable CurveD.model) = true ∧
    CurveF.charts.all (readable CurveF.model) = true := by decide +kernel

theorem two_units (a b : Fin 8) (ha : a.val % 2 = 1) (hb : b.val % 2 = 1) :
    a.val / 2 ^^^ (b.val / 2) = ((a.val*b.val) % 8) / 2 := by
  revert a b
  decide +kernel

theorem combine_four (a b : Fin 4) (i j : Fin 2) :
    ((4*i.val+a.val) ^^^ (4*j.val+b.val)) =
      4*((i.val+j.val)%2)+(a.val ^^^ b.val) := by
  revert a b i j
  decide +kernel

theorem combine_two (a b i j : Fin 2) :
    ((2*i.val+a.val) ^^^ (2*j.val+b.val)) =
      2*((i.val+j.val)%2)+(a.val ^^^ b.val) := by
  revert a b i j
  decide +kernel

end TwistCompatibility.Genus2.Curves.SquareClass
