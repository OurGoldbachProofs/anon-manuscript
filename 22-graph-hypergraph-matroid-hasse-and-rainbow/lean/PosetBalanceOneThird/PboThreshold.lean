import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import PosetBalanceOneThird.PboMean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird


noncomputable section

/-- A discrete geometric estimate on the interval [2,3]. -/
theorem small_scale (t : ℝ) (hl : 2 ≤ t) (hu : t ≤ 3) :
    3 * t * (1 + 1/t)^3 ≤ 11 * (3-1:ℝ) := by
  have ht : 0 < t := by linarith
  field_simp
  have h : 0 ≤ (3-t) * (3*t^2 - 4*t - 1) :=
    mul_nonneg (by linarith) (by nlinarith)
  nlinarith

theorem large_scale (t : ℝ) (hl : 3 ≤ t) :
    3 * t * (1 + 1/t)^(⌈t⌉₊ + 1) ≤ 11 * ((⌈t⌉₊ : ℝ) + 1 - 1) := by
  have ht : 0 < t := by linarith
  let m : ℝ := ⌈t⌉₊
  have hm : t ≤ m := Nat.le_ceil t
  have hu : m < t + 1 := Nat.ceil_lt_add_one ht.le
  have hr : 0 < 1 + 1/t := by positivity
  have h1 : (1 + 1/t) ^ t ≤ (11:ℝ)/4 := by
    rw [Real.rpow_def_of_pos hr]
    have he : Real.log (1+1/t) * t ≤ 1 := by
      rw [← le_div_iff₀ ht]
      linarith only [Real.log_le_sub_one_of_pos hr]
    exact (Real.exp_monotone he).trans (by linarith only [Real.exp_one_lt_d9])
  have h2 : (1 + 1/t) ^ (m-t) ≤ m/t := by
    have hs : (-1:ℝ) ≤ 1/t := by linarith [one_div_pos.mpr ht]
    apply le_trans (rpow_one_add_le_one_add_mul_self hs (sub_nonneg.mpr hm)
      (show m-t ≤ 1 by linarith))
    field_simp
    linarith
  have h3 : (1 + 1/t) ^ ⌈t⌉₊ ≤ (11:ℝ)/4 * (m/t) := by
    rw [← Real.rpow_natCast,show (⌈t⌉₊ : ℝ) = t + (m-t) by ring, Real.rpow_add hr]
    exact mul_le_mul h1 h2 (Real.rpow_nonneg hr.le _) (by norm_num)
  have h4 : 1 + 1/t ≤ (4:ℝ)/3 := by field_simp; linarith
  rw [pow_succ]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul h3 h4 hr.le (by have : 0 < m := ht.trans_le hm; positivity))
      (by positivity : 0 ≤ 3*t))
  change 3*t*(11/4*(m/t)*(4/3)) ≤ 11*(m+1-1)
  field_simp
  linarith

theorem threshold (E p t d : ℝ) (hp : 0 < p) (ht : 1 ≤ t)
    (hd : d ≤ E) (h0 : 5/2*(E-p) - 2*(p/t) - p*t ≤ d)
    (hk : ∀ k : ℕ, k*E - p*t*(1 + 1/t)^k ≤ d) : 3*E ≤ 11*p := by
  have ht' : 0 < t := by linarith
  by_cases hs : t ≤ 2
  · have h : 2*(p/t) + p*t ≤ 3*p := by
      field_simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hs)]
    linarith
  have he : ∃ k : ℕ, 1 < (k:ℝ) ∧ 3*t*(1+1/t)^k ≤ 11*((k:ℝ)-1) := by
    rcases le_total t 3 with h|h
    · refine ⟨3,by norm_num,?_⟩
      push_cast
      exact small_scale t (by linarith) h
    refine ⟨⌈t⌉₊ + 1,?_,?_⟩
    · push_cast; linarith [Nat.le_ceil t]
    push_cast
    exact large_scale t h
  obtain ⟨k,hk',hv⟩ := he
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hk')
  nlinarith only [hk k,hd,mul_le_mul_of_nonneg_left hv hp.le]

end
end PosetBalanceOneThird
