import TwistCompatibility.Genus2.Family.ParityQuadraticForm

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveH.Comparison

local notation "𝔹" => ZMod 2

def vanishingRows (w : Place) (l : List ℕ) : Bool :=
  let f := bits (2*w.h)
  l.all fun x => decide (quad w (f x) = 0) &&
    l.all fun y => decide (crossTerm w (f x) (f y) = 0)

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem fixed_rows (w : Place) : vanishingRows w w.B = true := by
  cases w <;> rename_i i <;> revert i <;> decide +kernel

theorem allowed_rows (w : Place) (hw : permitted w) : vanishingRows w w.L = true := by
  cases w <;> rename_i i <;> revert hw <;> simp only [permitted] <;> revert i <;> decide +kernel

theorem reference_rows (w : Place) : vanishingRows w (reference w) = true := by
  cases w <;> rename_i i <;> revert i <;> decide +kernel

end TwistCompatibility.Genus2.Curves.CurveH.Comparison
