import ErdosHajnalBlockadesAndSixVertexSystems.EhbBRodl
import ErdosHajnalBlockadesAndSixVertexSystems.EhbAPowers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Choose the exponent after the Rödl cost. -/
theorem small_critical_exponent (C : ℝ) (hC : 1 ≤ C) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/4 ∧ (16*C)^τ ≤ 2 := by
  have hl := Real.log_pos (show (1:ℝ) < 16*C by linarith)
  have ht := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨min (1/4) (Real.log 2 / Real.log (16*C)),
    lt_min (by norm_num) (div_pos ht hl), min_le_left _ _, ?_⟩
  rw [Real.rpow_def_of_pos (by linarith : 0 < 16*C)]
  apply (Real.exp_le_exp.mpr _).trans_eq (Real.exp_log (by norm_num : (0:ℝ) < 2))
  rw [mul_comm]
  exact (le_div_iff₀ hl).mp (min_le_right _ _)

theorem scale_gap {m x τ : ℝ} (hm : 1 ≤ m) (hx : 16777216 * m ≤ x) (ht : τ ≤ 1/4) :
    1032 * m^(1-2*τ) ≤ x^(1-2*τ) := by
  have root : (1032:ℝ) ≤ (16777216:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h := root.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (show (1:ℝ)/2 ≤ 1-2*τ by linarith))
  apply (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by linarith : 0 ≤ m) _)).trans
  rw [← Real.mul_rpow (by norm_num) (by linarith : 0 ≤ m)]
  exact Real.rpow_le_rpow (by linarith) hx (by linarith)

theorem peel_budget {m x p τ : ℝ} (hm : 1 ≤ m) (hx : 16777216 * m ≤ x)
    (ht : 0 < τ) (hu : τ ≤ 1/4) (hp : p ≤ 2*x^τ) :
    1 + m + 128 * p * m^(1-τ) ≤ x^(1-τ)/4 * m^τ := by
  have mx : m ≤ x := by linarith
  have pm : 0 < m := by linarith
  have px := pm.trans_le mx
  have idm : m^τ*m^(1-τ) = m := by
    rw [← Real.rpow_add pm, add_sub_cancel, Real.rpow_one]
  have lo : m ≤ x^τ*m^(1-τ) := by
    exact idm.symm.le.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow pm.le mx ht.le) (by positivity))
  have up := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg pm.le (1-τ))
  have step := mul_le_mul_of_nonneg_right (scale_gap hm hx hu)
    (show 0 ≤ x^τ*m^τ by positivity)
  have em : m^(1-2*τ)*m^τ = m^(1-τ) := by
    rw [← Real.rpow_add pm, show 1-2*τ+τ = 1-τ by ring]
  have ex : x^(1-2*τ)*x^τ = x^(1-τ) := by
    rw [← Real.rpow_add px, show 1-2*τ+τ = 1-τ by ring]
  have bound : 1032 * (x^τ*m^(1-τ)) ≤ x^(1-τ)*m^τ := by
    rw [← em, ← ex]
    linarith only [step]
  linarith only [hm, lo, up, bound]

theorem big_sparse_scale {n x p C τ : ℝ}
    (hn : 0 ≤ n) (hc : 1 ≤ C) (hx : n ≤ C*x) (ht : 0 < τ) (hu : τ ≤ 1/4)
    (hb : (16*C)^τ ≤ 2) (hp : 2 ≤ p) (bad : p < n^τ) :
    1 ≤ x^(1-τ)/4 ∧ p ≤ 2*x^τ ∧ x^(1-τ)/4*p < x := by
  have large : 16*C < n := by
    by_contra! no
    exact bad.not_ge ((Real.rpow_le_rpow hn no ht.le).trans (hb.trans hp))
  have cp : 0 < C := by linarith
  have lx : 16 < x := lt_of_mul_lt_mul_left (a := C) (by linarith) cp.le
  have xp : 0 < x := by linarith
  have b : p ≤ 2*x^τ := by
    apply (bad.le.trans (Real.rpow_le_rpow hn hx ht.le)).trans
    rw [Real.mul_rpow cp.le xp.le]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow cp.le (by linarith : C ≤ 16*C) ht.le).trans hb) (by positivity)
  have y : (4:ℝ) ≤ x^(1-τ) := by
    have z : (4:ℝ) ≤ (16:ℝ)^(1/2:ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    exact (z.trans (Real.rpow_le_rpow (by norm_num) lx.le (by norm_num))).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  refine ⟨by linarith, b, ?_⟩
  have e : x^(1-τ) * x^τ = x := by rw [← Real.rpow_add xp, sub_add_cancel, Real.rpow_one]
  linarith only [xp, e, mul_le_mul_of_nonneg_left b (Real.rpow_nonneg xp.le (1-τ))]

end Ehb
