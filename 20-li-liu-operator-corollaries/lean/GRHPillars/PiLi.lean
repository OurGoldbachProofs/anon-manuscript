module

public import GRHPillars.PiAbel
public import GRHPillars.PrimeEstimates

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PrimeAbel

theorem theta_crude (q a : ℕ) (hq : 1 ≤ q) {t : ℝ} (ht : 0 ≤ t) :
    |progressionTheta q a ⌊t⌋₊ - t / q.totient| ≤ 2 * t := by
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hθ : progressionTheta q a ⌊t⌋₊ ≤ Chebyshev.theta t := by
    unfold progressionTheta Chebyshev.theta
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
    · intro p hp _
      exact log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.pos)
  have hθ' : 0 ≤ progressionTheta q a ⌊t⌋₊ := by
    refine sum_nonneg fun p hp => log_nonneg ?_
    exact_mod_cast (mem_filter.mp hp).2.1.pos
  refine abs_sub_le_iff.mpr ⟨?_, by linarith [div_le_self ht hφ]⟩
  apply (sub_le_self _ (by positivity)).trans
  refine hθ.trans ((Chebyshev.theta_le_log4_mul_x ht).trans (mul_le_mul_of_nonneg_right ?_ ht))
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
  norm_num
  linarith [log_two_lt_d9]

/-- Keeping the outer scale `x` fixed lets the bound apply also when `t < q`.
Below `√x` we only need Chebyshev's elementary bound. -/
theorem theta_scaled {D : ℝ} (h : CharacterBound D) (hd : 0 < D)
    {x t : ℝ} (hx : 4 ≤ x) {q a : ℕ} (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ x)
    (ha : a.Coprime q) (ht : 2 ≤ t) (htx : t ≤ x) :
    |progressionTheta q a ⌊t⌋₊ - t / q.totient| ≤
      16 * (D + 3) * √x * log t ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hx0 : 0 < x := ht0.trans_le htx
  have hlog : 1/2 ≤ log t := by
    linarith [log_two_gt_d9, log_le_log (by norm_num : (0 : ℝ) < 2) ht]
  have hl2 : 1/4 ≤ log t ^ 2 := by nlinarith
  have hs : 1 ≤ √x := by rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
  have hroom : 2 * √x ≤ 16 * √x * log t ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hl2 (sqrt_nonneg x), hs]
  rcases le_total t (√x) with hsmall | hlarge
  · refine (theta_crude q a hq ht0.le).trans ?_
    refine (mul_le_mul_of_nonneg_left hsmall zero_le_two).trans (hroom.trans ?_)
    gcongr
    linarith
  have hN : 4 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; exact hx)
  have hNx := Nat.floor_le hx0.le
  have hNr : (4 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN
  have hl : log (3 * (⌊x⌋₊ : ℝ)) ≤ 4 * log t := by
    have hxt : x ≤ t ^ 2 := (Real.sqrt_le_left ht0.le).mp hlarge
    have hl' := log_le_log hx0 hxt
    rw [log_pow] at hl'
    norm_num at hl'
    linarith [log_three_mul_le hNr, log_le_log (show (0 : ℝ) < ⌊x⌋₊ by linarith) hNx]
  have hθ := theta_ap_uniform h ⌊x⌋₊ q a ⌊t⌋₊ hN hq (Nat.le_floor hqx) ha
    (Nat.floor_mono htx)
  have hf : |(⌊t⌋₊ : ℝ) / q.totient - t / q.totient| ≤ 1 := by
    have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    rw [abs_sub_comm, ← sub_div, abs_of_nonneg
      (div_nonneg (sub_nonneg.mpr (Nat.floor_le ht0.le)) (by positivity))]
    exact (div_le_self (sub_nonneg.mpr (Nat.floor_le ht0.le)) hφ).trans
      (by linarith [Nat.lt_floor_add_one t])
  refine (abs_sub_le _ _ _).trans ((add_le_add hθ hf).trans ?_)
  calc
    _ ≤ (D+2) * √x * (4 * log t) ^ 2 + 1 := by
      have : 0 ≤ log (3 * (⌊x⌋₊ : ℝ)) := log_nonneg (by linarith)
      gcongr
    _ ≤ _ := by linarith only [hroom, hs]

theorem integral_bound {x B : ℝ} (hx : 2 ≤ x) (hB : 0 ≤ B)
    (E : ℝ → ℝ) (hE : ∀ t ∈ Set.Icc 2 x, |E t| ≤ B * log t ^ 2) :
    |∫ t in 2..x, deriv (fun u : ℝ => (log u)⁻¹) t * E t| ≤ B * log x := by
  have hb : IntervalIntegrable (fun t : ℝ => B * (1 / t)) volume 2 x := by
    refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
    rw [Set.uIcc_of_le hx] at ht
    have : t ≠ 0 := by linarith [ht.1]
    fun_prop
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hx
    (Filter.Eventually.of_forall fun t ht => ?_) hb).trans ?_
  · have ht0 : 0 < t := by linarith [ht.1]
    have hl : 0 < log t := log_pos (by linarith [ht.1])
    rw [Real.norm_eq_abs, deriv_inv_log_apply, abs_mul, abs_div, abs_neg,
      abs_of_pos (inv_pos.mpr ht0), abs_of_pos (sq_pos_of_pos hl)]
    refine (mul_le_mul_of_nonneg_left (hE t ⟨ht.1.le, ht.2⟩) (by positivity)).trans_eq ?_
    field_simp
  rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos (by norm_num) (by linarith),
    Real.log_div (by linarith) (by norm_num)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (log_nonneg (by norm_num))) hB

theorem bound {D : ℝ} (h : CharacterBound D) (hd : 0 < D)
    {x : ℝ} (hx : 4 ≤ x) {q a : ℕ} (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ x)
    (ha : a.Coprime q) :
    |(progressionPi q a ⌊x⌋₊ : ℝ) - (∫ t in 2..x, 1 / log t) / q.totient| ≤
      (32 * (D + 3) + 4) * √x * log x := by
  have hx2 : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hl := one_le_log hx
  have hl0 : 0 < log x := by linarith
  have hs : 1 ≤ √x := by rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
  have he : |(progressionTheta q a ⌊x⌋₊ - x / q.totient) / log x| ≤
      16 * (D + 3) * √x * log x := by
    rw [abs_div, abs_of_pos hl0, div_le_iff₀ hl0, mul_assoc _ (log x), ← sq]
    exact theta_scaled h hd hx hq hqx ha hx2 le_rfl
  have hc : |2 / log 2 / q.totient| ≤ 4 * √x * log x := by
    have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    have h2 : 0 < log 2 := by linarith [log_two_gt_d9]
    rw [abs_of_nonneg (by positivity)]
    refine (div_le_self (by positivity) hφ).trans ?_
    apply le_trans (b := 4)
    · rw [div_le_iff₀ h2]
      linarith [log_two_gt_d9]
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hs hl)
  have hi := integral_bound hx2 (show 0 ≤ 16 * (D + 3) * √x by positivity)
    (fun t => progressionTheta q a ⌊t⌋₊ - t / q.totient) (fun _ ht => theta_scaled h hd hx hq hqx ha ht.1 ht.2)
  rw [error_identity q a hx2]
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add he hc)) hi).trans_eq
    (by ring))

end PrimeAbel

/-- A common positive coefficient for all the prime counting estimates. -/
def piLiConstant : ℝ := 32 * (psiConstant + 3) + 4

theorem piLiConstant_pos : 0 < piLiConstant := by
  have := psiConstant_pos
  unfold piLiConstant
  positivity

/-- Uniform Schoenfeld-scale error on the real half-line, in every reduced class. -/
theorem proved_pi_ap_li_uniform (hg : PrimitiveGRH) (x : ℝ) (q a : ℕ)
    (hx : 4 ≤ x) (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ x) (ha : a.Coprime q) :
    |(progressionPi q a ⌊x⌋₊ : ℝ) - (∫ t in 2..x, 1 / log t) / q.totient| ≤
      piLiConstant * √x * log x :=
  PrimeAbel.bound (character_bound hg) psiConstant_pos hx hq hqx ha

theorem proved_pi_ap_li (hg : PrimitiveGRH) (x : ℝ) (q a : ℕ)
    (hx : 4 ≤ x) (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ x) (ha : a.Coprime q) :
    |(progressionPi q a ⌊x⌋₊ : ℝ) - (∫ t in 2..x, 1 / log t) / q.totient| ≤
      piLiConstant * √x * log (3 * q * x) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have := piLiConstant_pos
  refine (proved_pi_ap_li_uniform hg x q a hx hq hqx ha).trans ?_
  exact mul_le_mul_of_nonneg_left (log_le_log (by linarith)
    (le_mul_of_one_le_left (by linarith) (by linarith))) (by positivity)

/-- Here the logarithmic integral has lower limit 2. -/
theorem proved_pi_li (hg : PrimitiveGRH) (x : ℝ) (hx : 4 ≤ x) :
    |(Nat.primeCounting ⌊x⌋₊ : ℝ) - (∫ t in 2..x, 1 / log t)| ≤
      piLiConstant * √x * log x := by
  simpa only [progressionPi_one, Nat.totient_one, Nat.cast_one, div_one] using
    proved_pi_ap_li_uniform hg x 1 0 hx le_rfl (by norm_num; linarith) (by decide)

end
end GRHPillars
