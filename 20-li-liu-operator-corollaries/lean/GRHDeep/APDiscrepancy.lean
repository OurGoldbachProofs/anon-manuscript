module

public import GRHDeep.APAbel
public import GRHApplications.Linnik

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open Finset Real MeasureTheory GRHPillars
open scoped Classical

namespace AP

variable {q a : ℕ} {x : ℝ}

theorem half_log (hx : 2 ≤ x) : 1 / 2 ≤ log x := by
  linarith [log_two_gt_d9, log_le_log (by norm_num : (0 : ℝ) < 2) hx]

theorem li_crude (hx : 2 ≤ x) : |li x| ≤ 2 * x := by
  rw [li, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hx (g := fun _ => 2)
    (Filter.Eventually.of_forall fun t ht => ?_) intervalIntegrable_const).trans ?_
  · have hl := half_log ht.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul]
  linarith

/-- Beyond the observation range a residue class contains at most one candidate. -/
theorem pi_large_modulus (a : ℕ) (hx : 0 ≤ x) (hqx : x < q) :
    progressionPi q a ⌊x⌋₊ ≤ 1 := by
  have hf := (Nat.floor_lt hx).mpr hqx
  refine card_le_one.mpr ?_
  intro p hp r hr
  obtain ⟨hp, _, hpa⟩ := mem_filter.mp hp
  obtain ⟨hr, _, hra⟩ := mem_filter.mp hr
  rw [Nat.mod_eq_of_lt ((mem_Icc.mp hp).2.trans_lt hf)] at hpa
  rw [Nat.mod_eq_of_lt ((mem_Icc.mp hr).2.trans_lt hf)] at hra
  exact hpa.trans hra.symm

theorem outside_range (a : ℕ) (hx : 2 ≤ x) (hq : 1 ≤ q) (h : x < 4 ∨ x < q) :
    |discrepancy q a x| ≤ 8 * √x := by
  have hx0 : 0 < x := by linarith
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hsq : x ≤ (2 * (q.totient:ℝ)) ^ 2 := by
    rcases h with h | h
    · nlinarith only [h, hφ]
    have h' : (q : ℝ) ≤ 2 * (q.totient:ℝ) ^ 2 := by
      exact_mod_cast GRHApplications.Linnik.le_two_totient_sq q
    nlinarith only [h, h', sq_nonneg (q.totient:ℝ)]
  have hpi : progressionPi q a ⌊x⌋₊ ≤ 4 := by
    rcases h with h | h
    · have hf : ⌊x⌋₊ < 4 := (Nat.floor_lt hx0.le).mpr (by norm_num; exact h)
      unfold progressionPi
      apply (card_filter_le _ _).trans
      rw [Nat.card_Icc]
      omega
    exact (pi_large_modulus a hx0.le h).trans (by decide)
  have hπ : (progressionPi q a ⌊x⌋₊ : ℝ) ≤ 4 := by exact_mod_cast hpi
  have hb : |li x / q.totient| ≤ 4 * √x := by
    rw [abs_div, Nat.abs_cast, div_le_iff₀ (by positivity)]
    refine (li_crude hx).trans ?_
    have hs := (Real.sqrt_le_left (show 0 ≤ 2 * (q.totient:ℝ) by positivity)).mpr hsq
    nlinarith only [mul_le_mul_of_nonneg_left hs (sqrt_nonneg x), sq_sqrt hx0.le]
  refine (abs_sub _ _).trans ?_
  rw [Nat.abs_cast]
  linarith only [hπ, hb, one_le_sqrt.mpr (show 1 ≤ x by linarith)]

/-- Uniform all the way through the range of moduli larger than the argument. -/
theorem discrepancy_bound (hg : PrimitiveGRH) (hx : 2 ≤ x) (hq : 1 ≤ q)
    (ha : a.Coprime q) :
    |discrepancy q a x| ≤ 4 * 10^18 * √x * log x := by
  have hl := half_log hx
  by_cases h : 4 ≤ x ∧ (q : ℝ) ≤ x
  · refine (proved_pi_ap_li_uniform hg x q a h.1 hq h.2 ha).trans ?_
    have hc : piLiConstant ≤ 4 * 10^18 := by
      unfold piLiConstant
      linarith only [psiConstant_le]
    gcongr
  push Not at h
  refine (outside_range a hx hq (or_iff_not_imp_left.mpr (fun hx4 => h (le_of_not_gt hx4)))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hl (sqrt_nonneg x), sqrt_nonneg x]

end AP

/-- Explicit prime-race discrepancy, without an upper bound on the modulus. -/
theorem prime_race_discrepancy (hg : PrimitiveGRH) (x : ℝ) (q a b : ℕ)
    (hx : 1 ≤ x) (hq : 1 ≤ q) (ha : a.Coprime q) (hb : b.Coprime q) :
    |(progressionPi q a ⌊x⌋₊ : ℝ) - progressionPi q b ⌊x⌋₊| ≤
      8 * 10^18 * √x * log (3 * x) := by
  rcases lt_or_ge x 2 with hx' | hx'
  · have hf : ⌊x⌋₊ < 2 := (Nat.floor_lt (by linarith : 0 ≤ x)).mpr (by norm_num; exact hx')
    have he (c : ℕ) : progressionPi q c ⌊x⌋₊ = 0 := by
      apply card_eq_zero.mpr
      refine filter_eq_empty_iff.mpr fun p hp h => ?_
      exact ((mem_Icc.mp hp).2.trans_lt hf).not_ge h.1.two_le
    have hl := GRHApplications.Linnik.one_le_log_three_mul hx
    rw [he, he, sub_self, abs_zero]
    positivity
  refine (abs_sub_le _ (AP.li x / q.totient) _).trans ?_
  rw [abs_sub_comm (AP.li x / q.totient)]
  refine (add_le_add (AP.discrepancy_bound hg hx' hq ha)
    (AP.discrepancy_bound hg hx' hq hb)).trans ?_
  have hl := log_le_log (by linarith : 0 < x) (by linarith : x ≤ 3 * x)
  linarith only [mul_le_mul_of_nonneg_left hl (sqrt_nonneg x)]

end
end GRHDeep
