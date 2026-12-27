module

public import EffectiveRothLehmerAndPisot.SmythCoefficients

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveRothLehmerAndPisot

noncomputable section
open PowerSeries
open scoped ComplexConjugate


lemma smReverse_map (p : Polynomial ℤ) :
    ((p.map (Int.castRingHom ℂ)).reverse.map (starRingEnd ℂ)) =
      p.reverse.map (Int.castRingHom ℂ) := by
  ext n
  have hi : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  rw [Polynomial.coeff_map, Polynomial.coeff_reverse,
    Polynomial.natDegree_map_eq_of_injective hi, Polynomial.coeff_map, Polynomial.coeff_map,
    Polynomial.coeff_reverse]
  simp

lemma smConstant_bound (p : Polynomial ℤ) :
    |(p.coeff 0 : ℝ)| ≤ (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
  simpa [Polynomial.coeff_map, Complex.norm_intCast] using
    Polynomial.norm_coeff_le_choose_mul_mahlerMeasure 0 (p.map (Int.castRingHom ℂ))

lemma smReverse_lift {p : Polynomial ℤ} (hp : p.Monic) (h0 : p.coeff 0 * p.coeff 0 = 1)
    (hne : p ≠ Polynomial.C (p.coeff 0) * p.reverse)
    {r : ℝ} (hr : 1 ≤ r) (hc : r^3 = r+1) :
    r ≤ (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
  let pp := p.map (Int.castRingHom ℂ)
  have hs : ‖(p.coeff 0 : ℂ)‖ = 1 := by
    rw [Complex.norm_intCast]
    have h : (p.coeff 0 : ℝ) * p.coeff 0 = 1 := by exact_mod_cast h0
    nlinarith only [h, sq_abs (p.coeff 0 : ℝ), abs_nonneg (p.coeff 0 : ℝ)]
  have hm : 0 < pp.mahlerMeasure := by
    exact Polynomial.mahlerMeasure_pos_of_ne_zero (hp.map _).ne_zero
  obtain ⟨d, hd, h⟩ := smMajorant_all pp
  have hd0 : constantCoeff d ≠ 0 := norm_pos_iff.mp (hd.symm ▸ hm)
  let u := C (constantCoeff d) * d⁻¹
  have hu : constantCoeff u = 1 := by
    rw [show u = C (constantCoeff d) * d⁻¹ by rfl, map_mul, constantCoeff_C,
      constantCoeff_inv, mul_inv_cancel₀ hd0]
  let a := Polynomial.C (p.coeff 0) * p
  have ha : constantCoeff (a : PowerSeries ℤ) = 1 := by
    simp [a, h0]
  have hb : constantCoeff (p.reverse : PowerSeries ℤ) = 1 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_reverse, hp.leadingCoeff]
  have hne' : (a : PowerSeries ℤ) ≠ (p.reverse : PowerSeries ℤ) := by
    intro he
    apply hne
    rw [← Polynomial.coe_inj.mp he]
    dsimp [a]
    rw [← mul_assoc, ← map_mul, h0, map_one, one_mul]
  refine smIntegral_quotient hr hc hm.le hu ha hb ?_ ?_ hne'
  · unfold smLift
    rw [← Polynomial.polynomial_map_coe]
    dsimp [a]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc]
    exact smBound_sign (smNormalise hd hd0 (fun n w ↦ (h n w).1)) _ hs
  · unfold smLift
    rw [← Polynomial.polynomial_map_coe, ← smReverse_map]
    exact smNormalise hd hd0 (fun n w ↦ (h n w).2)

/-- Smyth's sharp lower bound. Here the polynomial need not be irreducible. -/
theorem smyth_nonreciprocal {p : Polynomial ℤ} (hmon : p.Monic) (hp0 : p.coeff 0 ≠ 0)
    (hne : p ≠ Polynomial.C (p.coeff 0) * p.reverse)
    {r : ℝ} (hr : 1 ≤ r) (hc : r^3 = r+1) :
    r ≤ p.mapMahlerMeasure (algebraMap ℤ ℂ) := by
  change r ≤ (p.map (Int.castRingHom ℂ)).mahlerMeasure
  by_cases h : |(p.coeff 0 : ℝ)| < 2
  · have h' : |p.coeff 0| < 2 := by exact_mod_cast h
    rw [abs_lt] at h'
    have hs : p.coeff 0 = 1 ∨ p.coeff 0 = -1 := by omega
    exact smReverse_lift hmon (by rcases hs with h | h <;> norm_num [h]) hne hr hc
  · exact le_trans (by nlinarith only [hr, smPlastic_upper hr hc, h]) (smConstant_bound p)

theorem smyth_algebraic_integer {z : ℂ} (hz : IsIntegral ℤ z) (hn : z ≠ 0)
    (hnc : ¬IsConjRoot ℚ z z⁻¹) {r : ℝ} (hr : 1 ≤ r) (hc : r^3 = r+1) :
    r ≤ (minpoly ℤ z).mapMahlerMeasure (algebraMap ℤ ℂ) := by
  have hzq := hz.tower_top (A := ℚ)
  have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz
  have hs := minpoly.coeff_zero_ne_zero hzq hn
  rw [hmap, Polynomial.coeff_map] at hs
  refine smyth_nonreciprocal (minpoly.monic hz) (fun h ↦ hs (by rw [h, map_zero])) ?_ hr hc
  intro he
  apply hnc
  apply isConjRoot_of_aeval_eq_zero hzq
  rw [hmap, Polynomial.aeval_map_algebraMap, he, map_mul]
  apply mul_eq_zero_of_right
  let := invertibleOfNonzero hn
  have h := Polynomial.eval₂_reverse_mul_pow (algebraMap ℤ ℂ) z (minpoly ℤ z)
  rw [invOf_eq_inv, ← Polynomial.aeval_def, ← Polynomial.aeval_def, minpoly.aeval] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hn)

#print axioms smReverse_map
#print axioms smConstant_bound
#print axioms smReverse_lift
#print axioms smyth_nonreciprocal
#print axioms smyth_algebraic_integer

end
end EffectiveRothLehmerAndPisot
