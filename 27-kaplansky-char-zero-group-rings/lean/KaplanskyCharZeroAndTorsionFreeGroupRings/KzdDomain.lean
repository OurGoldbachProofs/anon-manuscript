import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdConstantTerm
import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdDenominator
import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdUnit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

theorem KzdPromislow.binaryDomain : NoZeroDivisors (MonoidAlgebra (ZMod 2) P) := by
  constructor
  intro x y h
  by_contra! ne
  obtain ⟨v,hv⟩ := initialExists ne.1
  obtain ⟨w,hw⟩ := initialExists ne.2
  exact initialNonzero (initialProduct hv hw) h

theorem KzdPromislow.integralDomain : NoZeroDivisors (MonoidAlgebra ℤ P) :=
  integralFromResidue (p := 2) (by decide) KzdPromislow.binaryDomain

theorem KzdPromislow.rationalDomain : NoZeroDivisors (MonoidAlgebra ℚ P) :=
  rationalFromIntegral KzdPromislow.integralDomain

theorem KzdPromislow.separation :
    NoZeroDivisors (MonoidAlgebra ℚ P) ∧ NoZeroDivisors BinaryRing ∧
    ∃ u : BinaryRing, IsUnit u ∧ u.coeff.support.card = 21 ∧
      ∀ g r, u ≠ MonoidAlgebra.single g r :=
  ⟨KzdPromislow.rationalDomain,KzdPromislow.binaryDomain,binarySum supportG,
    gardamUnit,gardamSize,gardamNontrivial⟩

end KaplanskyCharZeroAndTorsionFreeGroupRings
