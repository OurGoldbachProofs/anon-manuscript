import ZariskiCancellationCharZeroDimThree.ZczGCylinder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable (k : Type) [CommRing k] [CharP k 2]

/-- The explicit stable equivalence preserves x identically. -/
theorem gupta_preserves_x (m : ℕ) :
    guptaCylinder k m (Charts.base (guptaEquation k m) 0) = MvPolynomial.X 0 := by
  change Charts.cylPoint (guptaForward m (MvPolynomial.X (R := k))).1
    (gupta_chart_zero m _) (guptaForward m MvPolynomial.X).2
      (Charts.base (guptaEquation k m) 0) = _
  rw [Charts.cylPoint_base]
  rfl

end ZariskiCancellationCharZeroDimThree
