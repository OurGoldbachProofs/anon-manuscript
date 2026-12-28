module

public import SingmasterPascalAndErdosMoserSystems.SpmEmEquation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

theorem step_upper {x y : ℝ} (h1 : 1 ≤ x) (hy : x ≤ y) (k : ℕ) :
    (x - 1) ^ k ≤ Real.exp (-(k : ℝ) / y) * x ^ k := by
  have hx : 0 < x := by linarith
  have h0 : 0 ≤ x - 1 := by linarith
  have ht : x - 1 ≤ Real.exp (-1 / y) * x := by
    calc
      _ ≤ (-1 / y + 1) * x := by
        have hy' : 0 < y := hx.trans_le hy
        field_simp
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hx.le
  have he : -(k : ℝ) / y = (k : ℝ) * (-1 / y) := by ring
  rw [he, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ h0 ht _

theorem step_lower {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.exp (-(k : ℝ) / x) * (x + 1) ^ k ≤ x ^ k := by
  have ht : Real.exp (-(1 / x)) * (x + 1) ≤ x := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    calc
      _ = (1 / x + 1) * x := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hx.le
  rw [show -(k : ℝ) / x = (k : ℝ) * (-(1 / x)) by ring, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ht _

theorem exp_chord {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) (k : ℕ) :
    y * Real.exp (-(k : ℝ) / y) ≤ x * Real.exp (-(k : ℝ) / x) + (y - x) := by
  have hp := hx.trans_le hy
  have ht := convexOn_exp.2 (Set.mem_univ (-(k : ℝ) / x)) (Set.mem_univ (0 : ℝ))
    (show 0 ≤ x / y by positivity) (show 0 ≤ (y - x) / y by exact div_nonneg (by linarith) hp.le)
    (by field_simp; ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, Real.exp_zero,
    mul_one, show x / y * (-(k : ℝ) / x) = -(k : ℝ) / y by field_simp] at ht
  field_simp at ht
  simpa [neg_div] using ht

theorem weighted_step {x y : ℝ} (hx : 0 ≤ x) (hp : 0 < y) (hy : x ≤ y) (k : ℕ) :
    y * Real.exp (-(k : ℝ) / y) * (x + 1) ^ k ≤
      x * x ^ k + (y - x) * (x + 1) ^ k := by
  rcases hx.eq_or_lt with he | hpos
  · subst x
    have ht : Real.exp (-(k : ℝ) / y) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by simp) hp.le)
    simpa using mul_le_mul_of_nonneg_left ht hp.le
  have hc := mul_le_mul_of_nonneg_right (exp_chord hpos hy k)
    (show 0 ≤ (x + 1) ^ k by positivity)
  have hs := mul_le_mul_of_nonneg_left (step_lower hpos k) hx
  linarith

end Spm.Em
