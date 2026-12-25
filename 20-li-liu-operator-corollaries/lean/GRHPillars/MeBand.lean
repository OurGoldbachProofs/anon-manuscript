module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

/- Adapted from CentralZeroDensity (Apache-2.0). Changed namespace and imports. -/

public import GRHPillars.MeSynthesis

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open MeasureTheory Set Filter FourierTransform Complex
open scoped Topology

namespace Me

/-- Put a spectral density in `L²` using an integrable pointwise majorant. -/
lemma spectral_majorant {A : ℝ → ℂ} (hA : Integrable A) {g : ℝ → ℝ} (hg : Integrable g)
    (h : ∀ t, ‖A t‖ ^ 2 ≤ g t) :
    MemLp A 2 ∧ (∫ t, ‖A t‖ ^ 2) ≤ ∫ t, g t := by
  have hi : Integrable (fun t => ‖A t‖ ^ 2) := by
    apply hg.mono' (hA.aestronglyMeasurable.norm.pow 2)
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact h t
  exact ⟨(memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).mpr hi, integral_mono hi hg h⟩

lemma const_int (T M : ℝ) : Integrable ((Icc (-T) T).indicator (fun _ => M)) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)

lemma mult_bound {c M : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hM : 0 < M) {A : ℝ → ℂ}
    (h : ∀ t : ℝ, ‖A t‖ ≤ M / (1+|t|)) (t : ℝ) :
    ‖mult c A t‖ ≤ M := by
  have hb : ‖(c:ℂ) + t * I‖ ≤ 1 + |t| := by
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hc]
    exact add_le_add_left hc1 _
  rw [mult, norm_mul]
  exact (mul_le_mul (h t) hb (norm_nonneg _) (by positivity)).trans_eq
    (div_mul_cancel₀ M (by positivity))

/-- The derivative multiplier on the truncated spectrum costs one power of the length. -/
lemma low_mass {c M T : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hM : 0 < M) (hT : 0 < T)
    {A : ℝ → ℂ} (hA : Integrable A) (h : ∀ t : ℝ, ‖A t‖ ≤ M / (1+|t|)) :
    let B := mult c ((Icc (-T) T).indicator A)
    Integrable B ∧ MemLp B 2 ∧ (∫ t, ‖B t‖ ^ 2) ≤ 2*T*M^2 := by
  intro B
  have hm : AEStronglyMeasurable B volume := by
    exact (hA.indicator measurableSet_Icc).aestronglyMeasurable.mul
      (show AEStronglyMeasurable (fun t : ℝ => (c:ℂ) + t * I) volume by fun_prop)
  have hb : ∀ t, ‖B t‖ ≤ (Icc (-T) T).indicator (fun _ => M) t := by
    intro t
    by_cases ht : t ∈ Icc (-T) T
    · simpa only [B, mult, indicator_of_mem ht] using mult_bound hc hc1 hM h t
    · simp [B, mult, indicator_of_notMem ht]
  have hi := (const_int T M).mono' hm (Eventually.of_forall hb)
  have hs : ∀ t, ‖B t‖^2 ≤ (Icc (-T) T).indicator (fun _ => M^2) t := by
    intro t
    apply (pow_le_pow_left₀ (norm_nonneg _) (hb t) 2).trans
    by_cases ht : t ∈ Icc (-T) T <;> simp [ht]
  obtain ⟨h2, h3⟩ := spectral_majorant hi (const_int T (M^2)) hs
  refine ⟨hi, h2, h3.trans_eq ?_⟩
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
    max_eq_left (by linarith : 0 ≤ T - -T), smul_eq_mul]
  ring

/-- One-sided inverse-square majorant, cut off away from the origin. -/
def tail (T M : ℝ) : ℝ → ℝ :=
  (Ioi T).indicator (fun t => M^2 * t^(-2:ℝ))

lemma tail_int {T : ℝ} (hT : 0 < T) (M : ℝ) :
    Integrable (tail T M) ∧ (∫ t, tail T M t) = M^2/T := by
  have he : (-2:ℝ) < -1 := by norm_num
  constructor
  · exact (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_Ioi_rpow_of_lt he hT).const_mul (M^2))
  · rw [tail, integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt he hT, show (-2:ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    ring

lemma tail_nonneg {T : ℝ} (hT : 0 < T) (M t : ℝ) : 0 ≤ tail T M t := by
  by_cases ht : T < t
  · rw [tail, indicator_of_mem (mem_Ioi.mpr ht)]
    have := hT.trans ht
    positivity
  · simp [tail, ht]

lemma tail_bound {T M u : ℝ} (hT : 0 < T) (hM : 0 < M) (hu : T < u)
    {z : ℂ} (hz : ‖z‖ ≤ M/(1+u)) : ‖z‖^2 ≤ tail T M u := by
  have hu0 := hT.trans hu
  rw [tail, indicator_of_mem (mem_Ioi.mpr hu), Real.rpow_neg hu0.le, Real.rpow_two,
    ← div_eq_mul_inv, ← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hz.trans
    (div_le_div_of_nonneg_left hM.le hu0 (le_add_of_nonneg_left zero_le_one))) 2

lemma outside_bound {T M : ℝ} (hT : 0 < T) (hM : 0 < M) {A : ℝ → ℂ}
    (h : ∀ t : ℝ, ‖A t‖ ≤ M / (1+|t|)) (t : ℝ) :
    ‖(A - (Icc (-T) T).indicator A) t‖ ^ 2 ≤ tail T M t + tail T M (-t) := by
  rw [Pi.sub_apply]
  by_cases ht : t ∈ Icc (-T) T
  · rw [indicator_of_mem ht, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact add_nonneg (tail_nonneg hT M t) (tail_nonneg hT M (-t))
  rw [indicator_of_notMem ht, sub_zero]
  rcases lt_or_ge t (-T) with hlt | hle
  · have ht' : T < -t := by linarith
    apply le_add_of_nonneg_of_le (tail_nonneg hT M t)
    exact tail_bound hT hM ht' (by simpa [abs_of_neg (by linarith : t < 0)] using h t)
  · have ht' : T < t := lt_of_not_ge fun hge => ht ⟨hle,hge⟩
    apply le_add_of_le_of_nonneg _ (tail_nonneg hT M (-t))
    exact tail_bound hT hM ht' (by simpa [abs_of_pos (hT.trans ht')] using h t)

/-- Tail energy for the undifferentiated inverse transform. -/
lemma high_mass {T M : ℝ} (hT : 0 < T) (hM : 0 < M) {A : ℝ → ℂ}
    (hA : Integrable A) (h : ∀ t : ℝ, ‖A t‖ ≤ M / (1+|t|)) :
    let B := A - (Icc (-T) T).indicator A
    MemLp B 2 ∧ (∫ t, ‖B t‖ ^ 2) ≤ 2*M^2/T := by
  intro B
  have hb : Integrable B := hA.sub (hA.indicator measurableSet_Icc)
  obtain ⟨hi, he⟩ := tail_int hT M
  obtain ⟨h2, h3⟩ := spectral_majorant hb (hi.add hi.comp_neg) (outside_bound hT hM h)
  refine ⟨h2, h3.trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi hi.comp_neg, integral_neg_eq_self (tail T M), he]
  ring

end Me
end
end GRHPillars
