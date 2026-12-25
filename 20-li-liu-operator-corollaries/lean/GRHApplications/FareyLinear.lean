module

/- Adapted from TwistedPrimeSumGRH/MajorArcGRH.lean in
   goldbach-grh-circle-toolkit (Apache-2.0). The estimates below use the
   inclusive block, with arbitrary integer translates of the frequency. -/

public import GRHApplications.FareySpacing

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications.Farey
noncomputable section

open Finset GRHPillars

theorem chord {η : ℝ} (hη : |η| ≤ 1 / 2) : 4 * |η| ≤ ‖phase η - 1‖ := by
  have h : phase η = Complex.exp (Complex.I * ((2 * Real.pi * η : ℝ) : ℂ)) := by
    unfold phase
    congr 1
    push_cast
    ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two, show 2 * Real.pi * η / 2 = Real.pi * η by ring]
  have hx0 : 0 ≤ Real.pi * |η| := by positivity
  have hx1 : Real.pi * |η| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hj := Real.mul_le_sin hx0 hx1
  have hj' : 2 * |η| ≤ Real.sin (Real.pi * |η|) := by
    have : 2 / Real.pi * (Real.pi * |η|) = 2 * |η| := by field_simp
    linarith
  have hs : Real.sin (Real.pi * |η|) ≤ |Real.sin (Real.pi * η)| := by
    rcases le_total 0 η with h0 | h0
    · rw [abs_of_nonneg h0]
      exact le_abs_self _
    · rw [abs_of_nonpos h0, show Real.pi * -η = -(Real.pi * η) by ring, Real.sin_neg]
      exact neg_le_abs _
  linarith

theorem phase_shift (β : ℝ) (k : ℤ) : phase (β - k) = phase β := by
  unfold phase
  rw [Complex.ofReal_sub, Complex.ofReal_intCast, mul_sub, Complex.exp_sub,
    mul_comm _ (k:ℂ), Complex.exp_int_mul_two_pi_mul_I, div_one]

theorem linear_shift (N : ℕ) (β : ℝ) (k : ℤ) : linearSum N (β - k) = linearSum N β := by
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sub, show (n:ℝ)*k = ((↑n * k : ℤ) : ℝ) by push_cast; rfl, phase_shift]

/-- Geometric sum evaluated off the integers within half a period of zero. -/
theorem norm_linear {N : ℕ} {η : ℝ} (h0 : η ≠ 0) (hη : |η| ≤ 1 / 2) :
    ‖linearSum N η‖ ≤ 1 / (2 * |η|) := by
  have hpos : 0 < |η| := abs_pos.mpr h0
  have hge := chord hη
  have hne : phase η ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hge
    linarith
  have hT : linearSum N η =
      phase (N * η) * ∑ k ∈ range (6*N + 1 - N), phase η ^ k := by
    unfold linearSum block
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold phase
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hn (x : ℝ) : ‖phase x‖ = 1 := by
    rw [phase, Complex.norm_exp]
    simp
  rw [hT, geom_sum_eq hne, norm_mul, hn, one_mul, norm_div]
  have hnum : ‖phase η ^ (6*N + 1 - N) - 1‖ ≤ 2 := by
    calc
      _ ≤ ‖phase η ^ (6*N + 1 - N)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hn, one_pow, norm_one]; norm_num
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith only [hge, mul_le_mul_of_nonneg_right hnum hpos.le]

theorem norm_linear_bound (N q a : ℕ) (α : ℝ) {D : ℝ} (hD : 0 < D)
    (h : 1 / (2 * D) ≤ |displacement α q a|) : ‖linearSum N (α - (a:ℝ)/q)‖ ≤ D := by
  have hp : 0 < |displacement α q a| := lt_of_lt_of_le (by positivity) h
  rw [← linear_shift N _ (round (α - (a:ℝ)/q))]
  apply (norm_linear (abs_pos.mp hp) (abs_sub_round _)).trans
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h
  linarith

end
end GRHApplications.Farey
