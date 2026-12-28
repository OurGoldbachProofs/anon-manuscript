import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Complex
import NoetherCalogeroMoserAndBrauerObstructions.NcmCFischer
import NoetherCalogeroMoserAndBrauerObstructions.NcmCGalois
import NoetherCalogeroMoserAndBrauerObstructions.NcmCHensel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

open IsCyclotomicExtension

theorem eightOverCyclotomic :
    Nonempty (↥(regularField (CyclotomicField 8 ℚ) 8) ≃ₐ[CyclotomicField 8 ℚ]
      FractionRing (MvPolynomial (Fin 8) (CyclotomicField 8 ℚ))) :=
  by
  have : IsCyclotomicExtension {8} ℚ (CyclotomicField 8 ℚ) := by
    apply CyclotomicField.isCyclotomicExtension
  exact cyclicPurelyTranscendental _ 8 (zeta_spec 8 ℚ (CyclotomicField 8 ℚ))

theorem eightOverComplex :
    Nonempty (↥(regularField ℂ 8) ≃ₐ[ℂ] FractionRing (MvPolynomial (Fin 8) ℂ)) :=
  cyclicPurelyTranscendental _ 8 (Complex.isPrimitiveRoot_exp 8 (by decide))

theorem arithmeticContrast :
    ¬ IsCyclic (CyclotomicField 8 ℚ ≃ₐ[ℚ] CyclotomicField 8 ℚ) ∧
    (∀ p : ℕ, [Fact p.Prime] → ((∃ x : ℚ_[p], x ^ 8 = 16) ↔ p ≠ 2)) ∧
    ¬ ∃ x : ℚ, x ^ 8 = 16 :=
  by
  have : IsCyclotomicExtension {8} ℚ (CyclotomicField 8 ℚ) := by
    apply CyclotomicField.isCyclotomicExtension
  exact ⟨(cyclotomicEightWall _).1, fun p _ => wangPlace p, rationalSixteen⟩

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
