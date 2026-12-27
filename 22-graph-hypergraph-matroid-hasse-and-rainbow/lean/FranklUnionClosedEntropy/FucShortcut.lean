/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucPredictors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 1600000

namespace FranklUnionClosedEntropy

theorem shortcut_imp_PredBound {t v : Fin 4 → ℝ}
    (ht : ∀ s, 0 < t s) (hv : ∀ s, 0 < v s)
    (hshort : B_cell t v 0 ^ 4 +
      (B_cell t v 1 + B_cell t v 2 + B_cell t v 3 + B_cell t v 4 + B_cell t v 5) ^ 4 ≤ 1) :
    PredBound t v := by
  apply table_bound_imp_PredBound ht hv
  intro J hcompat
  have hW := W_table_ge_three_quarters_binEnt J hcompat
  have hkl := grouped_sixcell_kl ht hv J hcompat
  set P : Fin 6 → ℝ := fun c => ∑ p : Fin 4 × Fin 4, if cellOf p = c then J.p p else 0
  have hP_nn : ∀ c, 0 ≤ P c := fun c =>
    Finset.sum_nonneg fun p _ => by split_ifs; exact J.nonneg p; exact le_rfl
  have hP0 : P 0 = J.p (0, 0) := by
    simp only [P, Fintype.sum_prod_type, Fin.sum_univ_four, cellOf]
    norm_num
  have hP_sum : ∑ c : Fin 6, P c = 1 := by
    simp only [P]; rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, J.sum_eq_one]

  have hgrp2 := FinDist.log_sum_grouped (α := Fin 6) (β := Bool)
    P (B_cell t v) (fun c => decide (c ≠ 0)) hP_nn (B_cell_pos ht hv)
  have hPf : (∑ c : Fin 6, if decide (c ≠ 0) = false then P c else 0) = J.p (0, 0) := by
    simp [hP0]
  have hPt : (∑ c : Fin 6, if decide (c ≠ 0) = true then P c else 0) = 1 - J.p (0, 0) := by
    have : P 0 + (P 1 + P 2 + P 3 + P 4 + P 5) = 1 := by
      have := hP_sum; simp only [Fin.sum_univ_six] at this; linarith
    simp [Fin.sum_univ_six]; linarith
  have hBf : (∑ c : Fin 6, if decide (c ≠ 0) = false then B_cell t v c else 0) = B_cell t v 0 := by
    simp
  have hBt : (∑ c : Fin 6, if decide (c ≠ 0) = true then B_cell t v c else 0) =
      B_cell t v 1 + B_cell t v 2 + B_cell t v 3 + B_cell t v 4 + B_cell t v 5 := by
    simp [Fin.sum_univ_six]
  rw [Fintype.sum_bool] at hgrp2
  simp only [hPf, hPt, hBf, hBt] at hgrp2
  set z := J.p (0, 0)
  set B0 := B_cell t v 0
  set B1 := B_cell t v 1 + B_cell t v 2 + B_cell t v 3 + B_cell t v 4 + B_cell t v 5
  have hB0 : 0 < B0 := B_cell_pos ht hv 0
  have hB1 : 0 < B1 := by
    have := B_cell_pos ht hv 1; have := B_cell_pos ht hv 2
    have := B_cell_pos ht hv 3; have := B_cell_pos ht hv 4; have := B_cell_pos ht hv 5; linarith
  have hz0 : 0 ≤ z := J.nonneg (0, 0)
  have hz1 : z ≤ 1 := J.le_one (0, 0)

  have hterm0 : (if z = 0 then 0 else z * Real.log (B0 ^ 4 / z)) ≤ B0 ^ 4 - z := by
    by_cases hz : z = 0
    · simp only [hz, ↓reduceIte, sub_zero]; positivity
    · simp only [hz, ↓reduceIte]
      have hz_pos : 0 < z := lt_of_le_of_ne hz0 (Ne.symm hz)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (pow_pos hB0 4) hz_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hz_pos.le
      have hR : z * (B0 ^ 4 / z - 1) = B0 ^ 4 - z := by field_simp [hz_pos.ne']
      linarith
  have hterm1 : (if 1 - z = 0 then 0 else (1 - z) * Real.log (B1 ^ 4 / (1 - z))) ≤ B1 ^ 4 - (1 - z) := by
    by_cases h1z : 1 - z = 0
    · simp only [h1z, ↓reduceIte, sub_zero]; positivity
    · simp only [h1z, ↓reduceIte]
      have h1z_pos : 0 < 1 - z := lt_of_le_of_ne (by linarith) (Ne.symm h1z)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (pow_pos hB1 4) h1z_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog h1z_pos.le
      have hR : (1 - z) * (B1 ^ 4 / (1 - z) - 1) = B1 ^ 4 - (1 - z) := by field_simp [h1z_pos.ne']
      linarith
  have hrel0 : (3 / 4 : ℝ) * Real.negMulLog z + (if z = 0 then 0 else z * Real.log (z / B0)) =
      -(1 / 4 : ℝ) * (if z = 0 then 0 else z * Real.log (B0 ^ 4 / z)) := by
    by_cases hz : z = 0
    · simp [hz]
    · have hz_pos : 0 < z := lt_of_le_of_ne hz0 (Ne.symm hz)
      simp only [hz, ↓reduceIte, Real.negMulLog, Real.log_div hz_pos.ne' hB0.ne',
        Real.log_div (pow_pos hB0 4).ne' hz_pos.ne', Real.log_pow]
      push_cast; ring
  have hrel1 : (3 / 4 : ℝ) * Real.negMulLog (1 - z) + (if 1 - z = 0 then 0 else (1 - z) * Real.log ((1 - z) / B1)) =
      -(1 / 4 : ℝ) * (if 1 - z = 0 then 0 else (1 - z) * Real.log (B1 ^ 4 / (1 - z))) := by
    by_cases h1z : 1 - z = 0
    · simp [h1z]
    · have h1z_pos : 0 < 1 - z := lt_of_le_of_ne (by linarith) (Ne.symm h1z)
      simp only [h1z, ↓reduceIte, Real.negMulLog, Real.log_div h1z_pos.ne' hB1.ne',
        Real.log_div (pow_pos hB1 4).ne' h1z_pos.ne', Real.log_pow]
      push_cast; ring
  have hbe : binEnt z = Real.negMulLog z + Real.negMulLog (1 - z) := rfl
  linarith

end FranklUnionClosedEntropy
