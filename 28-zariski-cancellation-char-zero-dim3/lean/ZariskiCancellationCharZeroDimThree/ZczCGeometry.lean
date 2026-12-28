import ZariskiCancellationCharZeroDimThree.ZczCStabilization
import ZariskiCancellationCharZeroDimThree.ZczADimension
import ZariskiCancellationCharZeroDimThree.ZczLAffine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Stable

variable {R : Type} [CommRing R]

/-- The coordinate retained by the cylinder chart, before finite reindexing. -/
theorem indexed_p (k : Type) [CommRing k] (n : ℕ) :
    indexedCylinder k n (Charts.base (polynomial k n) none) = MvPolynomial.X none := by
  let a : Vars n → MvPolynomial (Vars n) k := MvPolynomial.X
  exact Charts.cylPoint_base (chart a).1 ((eval_poly (chart a).1).trans (chart_eq a))
    (chart a).2 none

variable (k : Type) [Field k] (n : ℕ)

theorem family_domain : IsDomain (Family k n) :=
  aeh_domain (chitayatCylinder k n)

theorem family_dim : ringKrullDim (Family k n) = (↑(n+1+3 : ℕ) : WithBot ℕ∞) :=
  aeh_dimension (n := n+1+3) (chitayatCylinder k n)

theorem family_cylinder_ML [CharZero k] : ML k (Polynomial (Family k n)) = ⊥ :=
  (ML_bot_iff_of_equiv (chitayatCylinder k n)).mpr ML_polynomial

end ZariskiCancellationCharZeroDimThree.Stable
