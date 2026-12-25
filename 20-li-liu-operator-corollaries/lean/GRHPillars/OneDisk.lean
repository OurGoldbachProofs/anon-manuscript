module

public import GRHPillars.OneComparison

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars.AtOne
noncomputable section
open Complex Contour Metric Set

/-- Choose an annulus power that offsets the growth on the outer circle.
The scale is bounded even at the smallest admissible modulus. -/
theorem exponent :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 2 ≤ q → ∃ n : ℕ,
      (n:ℝ) + 2 ≤ C * Real.log (Real.log (3 * (q : ℝ))) ∧
      Real.log (3 * (q : ℝ)) ≤ (5/4) ^ n := by
  have h : 0 < Real.log (5/4) := Real.log_pos (by norm_num)
  have h₆ : 1 < Real.log 6 := by
    have H := log_lower (q := 2) (by decide)
    norm_num at H
    exact H
  have h₆' := Real.log_pos h₆
  refine ⟨(Real.log (5/4))⁻¹ + 3 / Real.log (Real.log 6), by positivity, ?_⟩
  intro q hq
  let L := Real.log (3 * (q : ℝ))
  have hl : 1 < L := log_lower hq
  have hq' : 2 ≤ (q:ℝ) := by exact_mod_cast hq
  have hs : Real.log (Real.log 6) ≤ Real.log L :=
    Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) (by linarith))
  let n := ⌈Real.log L / Real.log (5/4)⌉₊
  refine ⟨n, ?_, ?_⟩
  · have hc : (n:ℝ) < Real.log L / Real.log (5/4) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.log_pos hl).le h.le)
    have hd : (3 / Real.log (Real.log 6)) * Real.log (Real.log 6) = 3 :=
      div_mul_cancel₀ _ h₆'.ne'
    change (n:ℝ) + 2 ≤ _ * Real.log L
    rw [add_mul, inv_mul_eq_div]
    linarith only [hc, hd, mul_le_mul_of_nonneg_left hs
      (by positivity : 0 ≤ 3 / Real.log (Real.log 6))]
  · apply (Real.log_le_log_iff (zero_lt_one.trans hl) (by positivity)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ h).mp (Nat.le_ceil _)

theorem radius_cost {m : ℝ} {n : ℕ} (hm : 2 ≤ m) (hn : (n:ℝ) + 2 = m) :
    (1 / (1 - m⁻¹)) ^ n ≤ Real.exp 1 := by
  have hp : 0 < m := by linarith
  have hi : m⁻¹ < 1 := (inv_lt_one₀ hp).mpr (by linarith)
  have hr : 0 < 1 - m⁻¹ := by linarith
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_pow, Real.log_exp]
  refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity))
    (Nat.cast_nonneg n)).trans ?_
  rw [show (1:ℝ) / (1 - m⁻¹) - 1 = 1 / (m-1) by
    have h : 0 < m - 1 := by linarith
    field_simp [h.ne']
    ring]
  rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < m-1)]
  linarith

def cost : ℝ := rate * (Real.exp 1 + 1)

theorem cost_pos : 0 < cost := by
  have := rate_pos
  unfold cost
  positivity

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- On the closed disk of radius one about two the logarithmic derivative
is uniformly bounded by a constant times the chosen scale. -/
theorem derivative_disk (hg : PrimitiveGRH) (hq : 2 ≤ q) (hχ : χ ≠ 1)
    {n : ℕ} (hn : Real.log (3 * (q : ℝ)) ≤ (5/4) ^ n) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖logDeriv χ.LFunction (2+w)‖ ≤ cost * ((n:ℝ) + 2) := by
  let m := (n:ℝ) + 2
  have hm : 2 ≤ m := le_add_of_nonneg_left (by positivity)
  have hp : 0 < m := by linarith
  have hi : m⁻¹ < 1 := (inv_lt_one₀ hp).mpr (by linarith)
  have hr : 0 < 1 - m⁻¹ := by linarith
  let J := fun z : ℂ => logDeriv χ.LFunction (2+z)
  have hin (z : ℂ) (hz : ‖z‖ ≤ 1 - m⁻¹) : ‖J z‖ ≤ rate * m := by
    have hs : 1 + m⁻¹ ≤ (2+z).re := by
      norm_num
      linarith [neg_le_abs z.re, abs_re_le_norm z]
    simpa only [inv_inv, J] using right_derivative χ hg (by positivity) hi.le hs
  have hd : DifferentiableOn ℂ J (closedBall 0 (5/4)) := by
    intro z hz
    have h := mem_closedBall_zero_iff.mp hz
    have hs : 1/2 < (2+z).re := by
      norm_num
      linarith [neg_le_abs z.re, abs_re_le_norm z]
    have h' := analytic_logDeriv χ (all_of_primitive hg) hs
    rw [regularizedL, ite_eq_right hχ] at h'
    exact (h'.comp (analyticAt_const.add analyticAt_id)).differentiableAt.differentiableWithinAt
  have hC := rate_pos
  have hL := log_lower hq
  have hout (z : ℂ) (hz : ‖z‖ ≤ 5/4) : ‖J z‖ ≤ rate * Real.log (3 * (q : ℝ)) :=
    outer_derivative χ hg hq hχ hz
  refine (Zeta.annulus hr (sub_le_self _ (by positivity)) (by norm_num)
    (by positivity) (by positivity) hd hin hout n hw).trans ?_
  have h₂ : Real.log (3 * (q : ℝ)) * (1 / (5/4)) ^ n ≤ 1 := by
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
    exact (div_le_one (by positivity)).mpr hn
  have h₁ : _ ≤ rate * m * Real.exp 1 := mul_le_mul_of_nonneg_left
    (radius_cost hm (n := n) rfl) (by positivity : 0 ≤ rate * m)
  rw [mul_assoc rate (Real.log _)]
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left (h₂.trans (by linarith : 1 ≤ m))
    hC.le)).trans_eq ?_
  unfold cost m
  ring

end
end GRHPillars.AtOne
