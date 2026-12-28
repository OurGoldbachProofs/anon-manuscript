module

public import SingmasterPascalAndErdosMoserSystems.SpmEmSummation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

theorem Scaled.exp_interval {a m k : ℕ} (h : Scaled a m k) :
    (a : ℝ) < Real.exp (-(k : ℝ) / m) * (a + 1 : ℝ) ∧
    Real.exp (-(k : ℝ) / m) * (a + 1 : ℝ) ≤ a + (a + 1 : ℝ) / m := by
  have hu := exp_geometric h.1 h.2.1
  have hl := exp_weighted h.1 h.2.1
  rw [h.2.2, Nat.cast_mul, Nat.cast_pow] at hu hl
  have hm : 0 < (m : ℝ) := by exact_mod_cast h.1
  have hp : 0 < (m : ℝ) ^ k := by positivity
  constructor
  · apply lt_of_mul_lt_mul_right _ hp.le
    convert hu using 1
    ring
  apply le_of_mul_le_mul_right _ hm
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul, div_mul_cancel₀ _ hm.ne']
  convert hl using 1 <;> ring

theorem Scaled.log_upper {a m k : ℕ} (h : Scaled a m k) (ha : 0 < a) :
    (k : ℝ) / m < Real.log (1 + 1 / (a : ℝ)) := by
  have ht := h.exp_interval.1
  rw [neg_div, Real.exp_neg, lt_inv_mul_iff₀ (Real.exp_pos _)] at ht
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  field_simp
  linarith

theorem Scaled.log_lower {a m k : ℕ} (h : Scaled a m k) (ha : 0 < a) :
    Real.log (1 + 1 / (a : ℝ)) ≤ (k : ℝ) / m + (1 + 1 / (a : ℝ)) / m := by
  have ht := h.exp_interval.2
  rw [neg_div, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at ht
  have hm : 0 < (m : ℝ) := by exact_mod_cast h.1
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  calc
    _ ≤ Real.exp ((k : ℝ) / m) * ((1 + 1 / (a : ℝ)) / m + 1) := by
      field_simp at ht ⊢
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le

theorem Solution.growth {m k : ℕ} (h : Solution m k) :
    Real.log 2 - 2 / (m : ℝ) ≤ (k : ℝ) / m ∧ (k : ℝ) / m < Real.log 2 := by
  have hl := h.scaled.log_lower (by decide)
  have hu := h.scaled.log_upper (by decide)
  norm_num at hl hu
  exact ⟨by linarith, hu⟩

theorem Solution.exponent_interval {m k : ℕ} (h : Solution m k) :
    (m : ℝ) * Real.log 2 - 2 ≤ k ∧ (k : ℝ) < m * Real.log 2 := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast h.1
  obtain ⟨hl, hu⟩ := h.growth
  rw [le_div_iff₀ hm, sub_mul, div_mul_cancel₀ _ hm.ne'] at hl
  rw [div_lt_iff₀ hm] at hu
  constructor <;> linarith

end Spm.Em
