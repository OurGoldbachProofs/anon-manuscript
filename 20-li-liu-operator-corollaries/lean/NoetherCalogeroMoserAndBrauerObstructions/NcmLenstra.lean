import NoetherCalogeroMoserAndBrauerObstructions.NcmDivisorAction
import NoetherCalogeroMoserAndBrauerObstructions.NcmBWallExact
import NoetherCalogeroMoserAndBrauerObstructions.NcmCLift
import NoetherCalogeroMoserAndBrauerObstructions.NcmCEighth

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

namespace Cyclic

/-- The regular field for order eight has no rational parametrization over ℚ. -/
theorem eightOverRationals :
    ¬ Nonempty (↥(regularField ℚ 8) ≃ₐ[ℚ] FractionRing (MvPolynomial (Fin 8) ℚ)) := by
  rintro ⟨e⟩
  let L := CyclotomicField 8 ℚ
  let : IsCyclotomicExtension {8} ℚ L := CyclotomicField.isCyclotomicExtension _ _
  let : IsGalois ℚ L := IsCyclotomicExtension.isGalois {8} ℚ L
  let : MulAction (ZMod 8)ˣ (WangPrime L) := primeGalois L
  obtain ⟨ψ,hψ,hτ⟩ := liftRegular L e
  exact wang_divisor_obstruction L ψ hψ hτ (rotationLabels L)
    (prime_actions_commute L) (galois_divisors L) (divisors_semi L)

theorem arithmetic_separation :
    (¬ Nonempty (↥(regularField ℚ 8) ≃ₐ[ℚ] RationalField ℚ 8)) ∧
    Nonempty (↥(regularField (CyclotomicField 8 ℚ) 8) ≃ₐ[CyclotomicField 8 ℚ]
      RationalField (CyclotomicField 8 ℚ) 8) ∧
    Nonempty (↥(regularField ℂ 8) ≃ₐ[ℂ] RationalField ℂ 8) :=
  ⟨eightOverRationals, eightOverCyclotomic, eightOverComplex⟩

end Cyclic

end NoetherCalogeroMoserAndBrauerObstructions
