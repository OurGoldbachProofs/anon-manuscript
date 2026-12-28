import ZariskiCancellationCharZeroDimThree.ZczGTestRings
import ZariskiCancellationCharZeroDimThree.ZczGNaturality
import ZariskiCancellationCharZeroDimThree.ZczParametrize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable (k : Type) [CommRing k] [CharP k 2]

/-- Gupta's line construction for exponents (4,6), with arbitrary power of x.
This is an algebra equivalence of the quotient cylinder, not just a bijection
on points over a field. -/
noncomputable def guptaCylinder (m : ℕ) :
    Charts.Cyl (guptaEquation k m) ≃ₐ[k] MvPolynomial (Fin 4) k :=
  Charts.freeChart (guptaEquation k m) (guptaForward m) (gupta_chart_zero m)
    (gupta_natural m) (fun h => gupta_chart_injective k m h) (gupta_chart_surjective m)

/-- The exponent choice m = e = p = 2 and s = 3 satisfies both
nondivisibility restrictions in the positive-characteristic example. -/
theorem gupta_example :
    (¬ (2 ^ 2 : ℕ) ∣ 3 * 2) ∧ (¬ (3 * 2 : ℕ) ∣ 2 ^ 2) ∧
      Nonempty (Polynomial (Charts.Hyp (guptaEquation k 2)) ≃ₐ[k] MvPolynomial (Fin 4) k) :=
  ⟨by decide, by decide, ⟨guptaCylinder k 2⟩⟩

end ZariskiCancellationCharZeroDimThree
