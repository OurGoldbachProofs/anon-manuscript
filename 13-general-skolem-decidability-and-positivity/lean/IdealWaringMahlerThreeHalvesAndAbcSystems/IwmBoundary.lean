module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmQuality

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem critical_base {u v : ℕ} (hv : 0 < v) (hu : v < u) :
    base u v < u ↔ u < v^2 := by
  have hp : 0 < (u:ℝ) := by exact_mod_cast hv.trans hu
  unfold base
  rw [div_pow, div_lt_iff₀ (by positivity), sq (u:ℝ), mul_lt_mul_iff_right₀ hp]
  norm_cast

theorem critical_exponent {u v : ℕ} (hv : 1 < v) (hu : v < u) :
    1 ≤ Real.log (base u v) / Real.log u ↔ v^2 ≤ u := by
  have hp : 1 < (u:ℝ) := by exact_mod_cast hv.trans hu
  have hv' : 0 < v := by omega
  rw [le_div_iff₀ (Real.log_pos hp), one_mul,
    Real.log_le_log_iff (by linarith) (base_pos hv' hu), ← not_lt, critical_base hv' hu, not_lt]

noncomputable def epsilon (u v : ℕ) :=
  (Real.log u - Real.log (base u v)) / (2 * Real.log (base u v))

theorem positive_margin {u v : ℕ} (hv : 1 < v) (hu : v < u) (hl : u < v^2) :
    0 < epsilon u v ∧ 1 < growth u v (epsilon u v) := by
  have hv' : 0 < v := by omega
  have hb := base_pos hv' hu
  have hlog := Real.log_pos (base_gt_one hv' hu)
  have lt := Real.log_lt_log hb ((critical_base hv' hu).mpr hl)
  have hp : 0 < (u:ℝ) := hb.trans ((critical_base hv' hu).mpr hl)
  constructor
  · exact div_pos (sub_pos.mpr lt) (by positivity)
  · unfold growth epsilon
    rw [one_lt_div (by positivity), ← Real.log_lt_log_iff (by positivity) hp, Real.log_rpow hb]
    field_simp
    linarith

end Iwm
