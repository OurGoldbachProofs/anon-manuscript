import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [IsDomain A] [Algebra k A]

/-- No nonzero algebraic element of a domain can vanish under a rational point. -/
theorem aeh_transcendental (v : A →ₐ[k] k) {u : A} (hu : u ≠ 0) (hv : v u = 0) :
    Transcendental k u := by
  intro ha
  exact (((IsAlgebraic.isIntegral ha).isUnit hu).map v).ne_zero hv

/-- A parameter at a rational point gives a copy of the affine line algebra. -/
theorem aeh_parameter_injective (v : A →ₐ[k] k) {u : A} (hu : u ≠ 0) (hv : v u = 0) :
    Function.Injective (Polynomial.aeval (R := k) u) :=
  transcendental_iff_injective.mp (aeh_transcendental v hu hv)

end ZariskiCancellationCharZeroDimThree
