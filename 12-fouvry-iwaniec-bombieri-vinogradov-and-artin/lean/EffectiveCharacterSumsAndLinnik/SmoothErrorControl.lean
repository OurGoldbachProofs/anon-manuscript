import EffectiveCharacterSumsAndLinnik.SmoothThreshold
import EffectiveCharacterSumsAndLinnik.LinnikCharacterInterfaces
import EffectiveCharacterSumsAndLinnik.SmoothNumbers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveCharacterSumsAndLinnik

noncomputable def normalizedError (L a : ℝ) : ℝ :=
  L / Real.log (L^a) *
    (|(∑ n ∈ Finset.Icc 1 ⌊L^a⌋₊, ArithmeticFunction.vonMangoldt n) - L^a| / L^a)

theorem error_at_power {C t₀ : ℝ} (h : PsiEstimate C t₀)
    {L a : ℝ} (hl : 1 < L) (ha : 2 < a) (ht : t₀ ≤ L^a) :
    normalizedError L a ≤ (C*a)*(Real.log L / L^(a/2-1)) := by
  have hl0 : 0 < L := by linarith
  have hy := Real.rpow_pos_of_pos hl0 a
  have ha0 : 0 < a := by linarith
  have hu : 0 < Real.log (L^a) := by rw [Real.log_rpow hl0]; exact mul_pos ha0 (Real.log_pos hl)
  unfold normalizedError
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h _ ht) hy.le)
    (div_pos hl0 hu).le)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hl0.le, mul_one_div, Real.rpow_sub hl0,
    Real.rpow_one, Real.log_rpow hl0]
  have hl' := Real.log_pos hl
  have he : L^a = L^(a/2)*L^(a/2) := by rw [← Real.rpow_add hl0, add_halves]
  rw [he]
  have hh := Real.rpow_pos_of_pos hl0 (a/2)
  apply le_of_eq
  field_simp

theorem normalized_limit {C t₀ : ℝ} (h : PsiEstimate C t₀) {a : ℝ} (ha : 2 < a) :
    Filter.Tendsto (fun x => normalizedError (Real.log x) a) Filter.atTop (nhds 0) := by
  have hu := (isLittleO_log_rpow_atTop (show 0 < a/2-1 by linarith)).tendsto_div_nhds_zero
  have hh := (hu.const_mul (C*a)).comp Real.tendsto_log_atTop
  rw [mul_zero] at hh
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop 1)] with x hx
    have hx' : 1 < Real.log x := hx
    have hp : 0 < Real.log x := by linarith
    have hq := Real.log_pos hx'
    unfold normalizedError
    rw [Real.log_rpow hp]
    have ha' : 0 < a := by linarith
    positivity
  · filter_upwards [Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop 1),
      ((tendsto_rpow_atTop (show 0 < a by linarith)).comp Real.tendsto_log_atTop).eventually
        (Filter.eventually_ge_atTop t₀)] with x hx ht
    exact error_at_power h hx ha ht

noncomputable def rankinLog (x : ℝ) (P : Finset ℕ) (s : ℝ) : ℝ :=
  s * Real.log x - ∑ p ∈ P, Real.log (1 - (p:ℝ)^(-s))

theorem saddle_minimum {x s t : ℝ} {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hs : 0 < s) (ht : 0 < t)
    (he : ∑ p ∈ P, (p:ℝ)^(-s) * Real.log p / (1-(p:ℝ)^(-s)) = Real.log x) :
    rankinLog x P s ≤ rankinLog x P t := by
  have g : (s-t)*Real.log x ≤ (∑ p ∈ P, Real.log (1-(p:ℝ)^(-s))) -
      ∑ p ∈ P, Real.log (1-(p:ℝ)^(-t)) := by
    rw [← he, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p h
    have hu : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
    have hz : 0 < (p:ℝ) := by linarith
    have e : (p:ℝ)^(-t) = (p:ℝ)^(-s)*Real.exp ((s-t)*Real.log p) := by
      rw [mul_comm (s-t), ← Real.rpow_def_of_pos hz, ← Real.rpow_add hz]
      ring_nf
    apply le_trans _ (saddle_support
      (Real.rpow_lt_one_of_one_lt_of_neg hu (neg_neg_of_pos hs))
      (Real.rpow_lt_one_of_one_lt_of_neg hu (neg_neg_of_pos ht))
      (Real.rpow_pos_of_pos hz _) _ e)
    exact le_of_eq (by ring)
  unfold rankinLog
  linarith only [g]

end EffectiveCharacterSumsAndLinnik
