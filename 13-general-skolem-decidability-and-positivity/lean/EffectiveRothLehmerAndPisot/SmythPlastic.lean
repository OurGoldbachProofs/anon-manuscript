module

public import EffectiveRothLehmerAndPisot.SmythBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveRothLehmerAndPisot

noncomputable section
open Polynomial
open scoped ComplexConjugate


def smPlasticPolynomial : Polynomial ℤ := X^3 - X - 1

theorem smPlastic_interval : ∃ r : ℝ,
    13247179572/10000000000 ≤ r ∧ r ≤ 13247179573/10000000000 ∧ r^3 = r+1 := by
  let f : ℝ → ℝ := fun t ↦ t^3 - t - 1
  obtain ⟨r, ⟨hl, hu⟩, h⟩ := intermediate_value_Icc
    (f := f) (a := 13247179572/10000000000) (b := 13247179573/10000000000)
    (by norm_num) (by unfold f; fun_prop) (show 0 ∈ _ by constructor <;> norm_num [f])
  dsimp [f] at h
  exact ⟨r, hl, hu, by linarith⟩

lemma smPlastic_minpoly {r : ℝ} (hc : r^3 = r+1) :
    IsIntegral ℤ (r : ℂ) ∧ minpoly ℤ (r : ℂ) = smPlasticPolynomial := by
  have hm : smPlasticPolynomial.Monic := by
    rw [smPlasticPolynomial, sub_sub]
    apply monic_X_pow_sub
    rw [show (X+1 : Polynomial ℤ) = X+C 1 by simp, degree_X_add_C]
    norm_num
  have ha : aeval (r : ℂ) smPlasticPolynomial = 0 := by
    have h : (r : ℂ)^3 = (r : ℂ) + 1 := by exact_mod_cast hc
    simp [smPlasticPolynomial, h]
  have hi : IsIntegral ℤ (r : ℂ) := ⟨smPlasticPolynomial, hm, ha⟩
  exact ⟨hi, eq_of_monic_of_associated (minpoly.monic hi) hm
    ((minpoly.irreducible hi).associated_of_dvd
      (X_pow_sub_X_sub_one_irreducible (by decide : (3 : ℕ) ≠ 1))
      (minpoly.isIntegrallyClosed_dvd hi ha))⟩

lemma smPlastic_asymmetry {r : ℝ} (hr : 1 < r) (hc : r^3 = r+1) :
    ¬IsConjRoot ℚ (r : ℂ) (r : ℂ)⁻¹ := by
  intro h
  obtain ⟨hi, hmin⟩ := smPlastic_minpoly hc
  have h0 := h.aeval_eq_zero
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi, aeval_map_algebraMap,
      hmin, smPlasticPolynomial, map_sub, map_sub, map_pow, aeval_X, map_one] at h0
  have ht : (r⁻¹)^3 - r⁻¹ - 1 = 0 := by exact_mod_cast h0
  field_simp at ht
  nlinarith only [ht, hc, hr]

lemma smPlastic_pair {r : ℝ} (hr : 13/10 ≤ r) (hu : r ≤ 4/3) :
    ∃ z : ℂ, z + conj z = -(r : ℂ) ∧ z * conj z = (r : ℂ)^2 - 1 ∧ ‖z‖ ≤ 1 := by
  let z : ℂ := ⟨-r/2, Real.sqrt (3*r^2/4-1)⟩
  have hn : Complex.normSq z = r^2 - 1 := by
    rw [show z = _ by rfl, Complex.normSq_mk, ← sq (Real.sqrt _), Real.sq_sqrt
      (by nlinarith only [hr])]
    ring
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [Complex.add_conj]
    change (↑(2 * (-r/2)) : ℂ) = -(r : ℂ)
    push_cast
    ring
  · rw [Complex.mul_conj, hn]
    push_cast
    rfl
  · rw [Complex.normSq_eq_norm_sq] at hn
    nlinarith only [hn, hr, hu]

lemma smPlastic_factor {r z : ℂ} (hc : r^3 = r+1) (ha : z + conj z = -r)
    (hm : z * conj z = r^2 - 1) :
    (X^3 - X - 1 : Polynomial ℂ) = (X-C r) * (X-C z) * (X-C (conj z)) := by
  have h : (X-C z) * (X-C (conj z)) =
      X^2 - C (z+conj z)*X + C (z*conj z) := by rw [map_add, map_mul]; ring
  rw [mul_assoc, h, ha, hm, map_neg, map_sub, map_pow, map_one]
  have e : C r ^ 3 = C r + 1 := by rw [← map_pow, hc, map_add, map_one]
  linear_combination e

theorem smPlastic_measure {r : ℝ} (hr : 13/10 ≤ r) (hu : r ≤ 4/3) (hc : r^3 = r+1) :
    smPlasticPolynomial.mapMahlerMeasure (algebraMap ℤ ℂ) = r := by
  obtain ⟨z, h1, h2, h3⟩ := smPlastic_pair hr hu
  have h : (r : ℂ)^3 = (r : ℂ)+1 := by exact_mod_cast hc
  rw [mapMahlerMeasure_eq, smPlasticPolynomial, Polynomial.map_sub, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, smPlastic_factor h h1 h2,
    mahlerMeasure_mul, mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C,
    mahlerMeasure_X_sub_C, Complex.norm_conj, max_eq_left h3, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r), max_eq_right (by linarith : 1 ≤ r),
    mul_one, mul_one]

theorem smyth_sharp :
    ∃ r : ℝ, 13247179572/10000000000 ≤ r ∧ r ≤ 13247179573/10000000000 ∧
      r^3 = r+1 ∧ IsIntegral ℤ (r : ℂ) ∧ (r : ℂ) ≠ 0 ∧ ¬IsConjRoot ℚ (r : ℂ) (r : ℂ)⁻¹ ∧
      (minpoly ℤ (r : ℂ)).mapMahlerMeasure (algebraMap ℤ ℂ) = r ∧
      ∀ z : ℂ, IsIntegral ℤ z → z ≠ 0 → ¬IsConjRoot ℚ z z⁻¹ →
        r ≤ (minpoly ℤ z).mapMahlerMeasure (algebraMap ℤ ℂ) := by
  obtain ⟨r, hl, hu, hc⟩ := smPlastic_interval
  obtain ⟨hi, hmin⟩ := smPlastic_minpoly hc
  refine ⟨r, hl, hu, hc, hi, ?_, smPlastic_asymmetry (by linarith) hc, ?_, ?_⟩
  · exact_mod_cast (by linarith : r ≠ 0)
  · rw [hmin, smPlastic_measure (by linarith : 13/10 ≤ r) (by linarith) hc]
  · exact fun _ h1 h2 h3 ↦ smyth_algebraic_integer h1 h2 h3 (by linarith) hc

#print axioms smPlastic_interval
#print axioms smPlastic_minpoly
#print axioms smPlastic_asymmetry
#print axioms smPlastic_pair
#print axioms smPlastic_factor
#print axioms smPlastic_measure
#print axioms smyth_sharp

end
end EffectiveRothLehmerAndPisot
