import NoetherCalogeroMoserAndBrauerObstructions.NcmFOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open MvPolynomial

variable (k : Type*) [Field k] (n : ℕ)

/-- Invariant fractions come from fractions of invariant polynomials even in
modular characteristic. This argument does not use an averaging operator. -/
theorem symmetric_fraction (x : ratField k n) (hx : x ∈ symField k n) :
    ∃ a b : MvPolynomial (Fin n) k, a.IsSymmetric ∧ b.IsSymmetric ∧ b ≠ 0 ∧
      x = algebraMap _ (ratField k n) a / algebraMap _ (ratField k n) b := by
  let ι := algebraMap (MvPolynomial (Fin n) k) (ratField k n)
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  obtain ⟨p, q, hq, hpq⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin n) k) x
  have hq' : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hb := orbitDenominator_nonzero k n q hq'
  have hs := orbitDenominator_symmetric k n q
  obtain ⟨r, hr⟩ := dvd_orbitDenominator k n q
  have hnum : x * ι (orbitDenominator k n q) = ι (p * r) := by
    rw [hr, map_mul, ← mul_assoc, map_mul]
    exact congrArg (· * ι r) ((eq_div_iff ((map_ne_zero_iff ι hinj).2 hq')).mp hpq.symm)
  refine ⟨p * r, orbitDenominator k n q, ?_, hs, hb, ?_⟩
  · apply (symmetric_iff_image_mem k n _).mpr
    rw [← hnum]
    exact (symField k n).mul_mem hx ((symmetric_iff_image_mem k n _).mp hs)
  · exact (eq_div_iff ((map_ne_zero_iff ι hinj).2 hb)).mpr hnum

theorem symmetric_fraction_iff (x : ratField k n) :
    x ∈ symField k n ↔ ∃ a b : MvPolynomial (Fin n) k, a.IsSymmetric ∧ b.IsSymmetric ∧
      b ≠ 0 ∧ x = algebraMap _ (ratField k n) a / algebraMap _ (ratField k n) b := by
  refine ⟨symmetric_fraction k n x, ?_⟩
  rintro ⟨a, b, ha, hb, _, rfl⟩
  exact (symField k n).div_mem ((symmetric_iff_image_mem k n _).mp ha)
    ((symmetric_iff_image_mem k n _).mp hb)

end

end NoetherCalogeroMoserAndBrauerObstructions
