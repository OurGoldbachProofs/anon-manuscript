/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucSupportingLine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 1600000

namespace FranklUnionClosedEntropy

lemma low_check_q0 :
    12 * 997 * (UNIT : ℤ) < 608 * hbLo 997 1000 := by decide

lemma low_check_excess_clean :
    (2000 : ℤ) * 11 * 2 * 608 *
      (1000 * (UNIT : ℤ) + 1000 * quicklogLo 1000 3 - 1000 * (LOG2_HI : ℤ) - 6 * (UNIT : ℤ)) ≥
    (4 : ℤ) * 6001 * 1000 * (1000 * (UNIT : ℤ) + 1000 * quicklogLo 1000 3) := by decide

lemma low_check_denom_pos :
    (0 : ℤ) < (UNIT : ℤ) + quicklogLo 1000 3 := by decide

theorem low_entropy_site_bound {n : ℕ} (μ : FinDist (Word n)) (i : Fin n)
    (hm : (608 : ℝ) / 1000 ≤ (μ.map (fun x => x i)).p false)
    (he : e_site μ i ≤ (12 : ℝ) / 1000) :
    (1 : ℝ) / 2000 * e_site μ i ≤ S_site μ i := by
  have hS_lin := S_site_ge_low_linear μ i
  have he_nn : 0 ≤ e_site μ i := FinDist.Hcond_nonneg _ _ _
  have hu_nn : 0 ≤ u_site μ i := FinDist.Hcond_nonneg _ _ _
  by_cases he0 : e_site μ i = 0
  · rw [he0] at hS_lin ⊢; linarith
  have he_pos : 0 < e_site μ i := lt_of_le_of_ne he_nn (Ne.symm he0)
  set m := (μ.map (fun x => x i)).p false
  have hm_pos : 0 < m := by linarith
  have hm_le1 : m ≤ 1 := (μ.map (fun x => x i)).le_one false
  rcases exists_entRatio_eq (div_pos he_pos hm_pos) with ⟨q, ⟨hq0, hq1⟩, hAq⟩
  have hu_ge : m ^ 2 * entRatio (q ^ 2) ≤ u_site μ i :=
    u_site_ge_sq_entRatio μ i hq0 hq1 hm_pos hAq

  have hq_gt : (997 : ℝ) / 1000 < q := by
    have hhb := hbLo_le_binEnt (x := 997) (n := 1000) (by norm_num) (by norm_num)
    have hq0_num : ((12 : ℝ) * 997 * (UNIT : ℝ)) < 608 * ((hbLo 997 1000 : ℤ) : ℝ) := by
      exact_mod_cast low_check_q0
    have hU : (0 : ℝ) < (UNIT : ℝ) := by norm_num [UNIT]
    have hAq0 : (12 : ℝ) / 1000 / ((608 : ℝ) / 1000) < entRatio (997 / 1000) := by
      unfold entRatio
      have hbin : ((hbLo 997 1000 : ℤ) : ℝ) / ((1000 * UNIT : ℕ) : ℝ) ≤ binEnt (997 / 1000) := by
        simpa using hhb
      have h1 : (12 : ℝ) / 1000 / ((608 : ℝ) / 1000) <
          (((hbLo 997 1000 : ℤ) : ℝ) / ((1000 * UNIT : ℕ) : ℝ)) / ((997 : ℝ) / 1000) := by
        push_cast
        rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
        have hden : (0 : ℝ) < 1000 * (UNIT : ℝ) := by positivity
        rw [mul_comm (((hbLo 997 1000 : ℤ) : ℝ) / (1000 * (UNIT : ℝ))),
            ← mul_div_assoc ((608 : ℝ) / 1000), lt_div_iff₀ hden]
        linarith
      exact h1.trans_le (div_le_div_of_nonneg_right hbin (by norm_num))
    have hAq_lt : entRatio q < entRatio (997 / 1000) := by
      have hle : e_site μ i / m ≤ (12 : ℝ) / 1000 / ((608 : ℝ) / 1000) := by
        calc e_site μ i / m ≤ (12 : ℝ) / 1000 / m := div_le_div_of_nonneg_right he hm_pos.le
          _ ≤ (12 : ℝ) / 1000 / ((608 : ℝ) / 1000) :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm
      linarith
    by_contra hle
    have hq_le : q ≤ (997 : ℝ) / 1000 := le_of_not_gt hle
    have := entRatio_strictAntiOn.antitoneOn ⟨hq0, hq1.le⟩ ⟨by norm_num, by norm_num⟩ hq_le
    linarith

  set d : ℝ := 1 - q
  have hd0 : 0 < d := by linarith
  have hd_lt : d < (3 : ℝ) / 1000 := by linarith
  have h1pq_gt : 1 < 1 + q := by linarith
  have h1pq_lt : 1 + q < 2 := by linarith
  have hd2_pos : 0 < d * (1 + q) := by positivity
  have hd2_lt1 : d * (1 + q) < 1 := by nlinarith
  have hbe_q2 : d * (1 + q) * (1 - Real.log (d * (1 + q)) - d * (1 + q)) ≤ binEnt (q ^ 2) := by
    have hsym : binEnt (q ^ 2) = binEnt (d * (1 + q)) := by
      rw [← binEnt_symm]; congr 1; simp only [d]; ring
    rw [hsym]
    exact binEnt_ge_small hd2_pos hd2_lt1
  have hbe_q : binEnt q ≤ d * (1 - Real.log d) := by
    rw [← binEnt_symm]
    exact binEnt_le_small hd0 (by linarith)
  have hlog_d_lt : Real.log d < Real.log ((3 : ℝ) / 1000) := Real.log_lt_log hd0 hd_lt
  have hlog_d0_le : (quicklogLo 1000 3 : ℝ) / (UNIT : ℝ) ≤ -Real.log ((3 : ℝ) / 1000) := by
    have hql := quicklogLo_le_log (a := 1000) (b := 3) (by norm_num) (by norm_num)
    have hinv : Real.log ((1000 : ℝ) / 3) = -Real.log ((3 : ℝ) / 1000) := by
      rw [← Real.log_inv, inv_div]
    simpa [hinv] using hql
  have hU : (0 : ℝ) < (UNIT : ℝ) := by norm_num [UNIT]
  have hD_pos_int : (0 : ℝ) < (UNIT : ℝ) + (quicklogLo 1000 3 : ℝ) := by
    exact_mod_cast low_check_denom_pos
  set L : ℝ := 1 + (quicklogLo 1000 3 : ℝ) / (UNIT : ℝ)
  have hL_pos : 0 < L := by
    simp only [L]
    rw [show (1 : ℝ) + (quicklogLo 1000 3 : ℝ) / (UNIT : ℝ) =
        ((UNIT : ℝ) + (quicklogLo 1000 3 : ℝ)) / (UNIT : ℝ) by field_simp [hU.ne']]
    exact div_pos hD_pos_int hU
  have h1m_logd_ge : L ≤ 1 - Real.log d := by linarith
  have h1m_logd_pos : 0 < 1 - Real.log d := lt_of_lt_of_le hL_pos h1m_logd_ge
  have hlog_1pq : Real.log (1 + q) ≤ (LOG2_HI : ℝ) / (UNIT : ℝ) :=
    (Real.log_le_log (by linarith) h1pq_lt.le).trans log_two_le_LOG2_HI
  have hnum_ge : 1 - Real.log d - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 6 / 1000) ≤
      1 - Real.log (d * (1 + q)) - d * (1 + q) := by
    rw [Real.log_mul hd0.ne' (by linarith)]
    have h2d : d * (1 + q) ≤ 6 / 1000 := by nlinarith
    linarith
  have hfrac_ge : 1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 6 / 1000) / L ≤
      (1 - Real.log (d * (1 + q)) - d * (1 + q)) / (1 - Real.log d) := by
    have h1 : (1 - Real.log d - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 6 / 1000)) / (1 - Real.log d) =
        1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 6 / 1000) / (1 - Real.log d) := by
      field_simp [h1m_logd_pos.ne']
    have hnum_nn : 0 ≤ (LOG2_HI : ℝ) / (UNIT : ℝ) + 6 / 1000 := by
      have : (0 : ℝ) ≤ (LOG2_HI : ℝ) := by positivity
      positivity
    have h2 : ((LOG2_HI : ℝ) / (UNIT : ℝ) + 6 / 1000) / (1 - Real.log d) ≤
        ((LOG2_HI : ℝ) / (UNIT : ℝ) + 6 / 1000) / L :=
      div_le_div_of_nonneg_left hnum_nn hL_pos h1m_logd_ge
    calc 1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 6 / 1000) / L
        ≤ 1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 6 / 1000) / (1 - Real.log d) := by linarith
      _ = (1 - Real.log d - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 6 / 1000)) / (1 - Real.log d) := h1.symm
      _ ≤ (1 - Real.log (d * (1 + q)) - d * (1 + q)) / (1 - Real.log d) :=
          div_le_div_of_nonneg_right hnum_ge h1m_logd_pos.le
  have hbe_q_pos : 0 < binEnt q := by
    have : e_site μ i / m = binEnt q / q := hAq.symm
    have hpos : 0 < binEnt q / q := by rw [← this]; exact div_pos he_pos hm_pos
    exact (div_pos_iff_of_pos_right hq0).mp hpos
  have hu_over_e : 2 * ((608 : ℝ) / 1000) * (1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 6 / 1000) / L) *
      e_site μ i ≤ u_site μ i := by
    have he_formula : e_site μ i = m * (binEnt q / q) := by
      have := hAq.symm; unfold entRatio at this; field_simp [hm_pos.ne'] at this ⊢; linarith
    have h1pq_div_q : (2 : ℝ) ≤ (1 + q) / q := by
      rw [le_div_iff₀ hq0]; linarith
    have hfactor_nn : 0 ≤ 1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 6 / 1000) / L := by
      have hc : ((4 : ℝ) * 6001 * 1000) * (1000 * (UNIT : ℝ) + 1000 * (quicklogLo 1000 3 : ℝ)) ≤
          (2000 : ℝ) * 11 * 2 * 608 *
            (1000 * (UNIT : ℝ) + 1000 * (quicklogLo 1000 3 : ℝ) - 1000 * (LOG2_HI : ℝ) - 6 * (UNIT : ℝ)) := by
        exact_mod_cast low_check_excess_clean
      have hnum_pos : 0 ≤ 1000 * (UNIT : ℝ) + 1000 * (quicklogLo 1000 3 : ℝ) -
          1000 * (LOG2_HI : ℝ) - 6 * (UNIT : ℝ) := by nlinarith
      have hrew : 1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 6 / 1000) / L =
          (1000 * (UNIT : ℝ) + 1000 * (quicklogLo 1000 3 : ℝ) - 1000 * (LOG2_HI : ℝ) - 6 * (UNIT : ℝ)) /
          (1000 * (UNIT : ℝ) + 1000 * (quicklogLo 1000 3 : ℝ)) := by
        simp only [L]; field_simp [hU.ne', hD_pos_int.ne']; ring
      rw [hrew]
      exact div_nonneg hnum_pos (by linarith)
    have hq_ratio : 2 * (1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 6 / 1000) / L) * binEnt q ≤
        binEnt (q ^ 2) / q := by
      have hA : (1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 6 / 1000) / L) * (d * (1 - Real.log d)) ≤
          d * (1 - Real.log (d * (1 + q)) - d * (1 + q)) := by
        have := mul_le_mul_of_nonneg_right hfrac_ge (mul_nonneg hd0.le h1m_logd_pos.le)
        have hrew : (1 - Real.log (d * (1 + q)) - d * (1 + q)) / (1 - Real.log d) *
            (d * (1 - Real.log d)) = d * (1 - Real.log (d * (1 + q)) - d * (1 + q)) := by
          field_simp [h1m_logd_pos.ne']
        linarith
      have hB : (1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 6 / 1000) / L) * binEnt q ≤
          d * (1 - Real.log (d * (1 + q)) - d * (1 + q)) :=
        (mul_le_mul_of_nonneg_left hbe_q hfactor_nn).trans hA
      have hC : 2 * ((1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 6 / 1000) / L) * binEnt q) ≤
          ((1 + q) / q) * (d * (1 - Real.log (d * (1 + q)) - d * (1 + q))) :=
        mul_le_mul h1pq_div_q hB (mul_nonneg hfactor_nn hbe_q_pos.le) (by positivity)
      have hD : ((1 + q) / q) * (d * (1 - Real.log (d * (1 + q)) - d * (1 + q))) ≤
          binEnt (q ^ 2) / q := by
        have hrew : ((1 + q) / q) * (d * (1 - Real.log (d * (1 + q)) - d * (1 + q))) =
            (d * (1 + q) * (1 - Real.log (d * (1 + q)) - d * (1 + q))) / q := by ring
        rw [hrew]
        exact div_le_div_of_nonneg_right hbe_q2 hq0.le
      linarith
    have hmain : 2 * ((608 : ℝ) / 1000) * (1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 6 / 1000) / L) *
        e_site μ i ≤ m ^ 2 * entRatio (q ^ 2) := by
      rw [he_formula]
      unfold entRatio
      have hmul1 : (608 : ℝ) / 1000 * (2 * (1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 6 / 1000) / L) * binEnt q) ≤
          m * (binEnt (q ^ 2) / q) :=
        mul_le_mul hm hq_ratio (by positivity) hm_pos.le
      have hmul2 := mul_le_mul_of_nonneg_left hmul1 (div_nonneg hm_pos.le hq0.le)
      have hL : m / q * ((608 : ℝ) / 1000 * (2 * (1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 6 / 1000) / L) * binEnt q)) =
          2 * ((608 : ℝ) / 1000) * (1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 6 / 1000) / L) * (m * (binEnt q / q)) := by
        ring
      have hR : m / q * (m * (binEnt (q ^ 2) / q)) = m ^ 2 * (binEnt (q ^ 2) / q ^ 2) := by
        rw [sq, sq]; ring
      linarith
    exact hmain.trans hu_ge

  have hcoef : (3 : ℝ) + 1 / 2000 ≤
      (11 / 4 : ℝ) * (2 * ((608 : ℝ) / 1000) * (1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 6 / 1000) / L)) := by
    have hc : ((4 : ℝ) * 6001 * 1000) * (1000 * (UNIT : ℝ) + 1000 * (quicklogLo 1000 3 : ℝ)) ≤
        (2000 : ℝ) * 11 * 2 * 608 *
          (1000 * (UNIT : ℝ) + 1000 * (quicklogLo 1000 3 : ℝ) - 1000 * (LOG2_HI : ℝ) - 6 * (UNIT : ℝ)) := by
      exact_mod_cast low_check_excess_clean
    have hrew : 1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 6 / 1000) / L =
        (1000 * (UNIT : ℝ) + 1000 * (quicklogLo 1000 3 : ℝ) - 1000 * (LOG2_HI : ℝ) - 6 * (UNIT : ℝ)) /
        (1000 * (UNIT : ℝ) + 1000 * (quicklogLo 1000 3 : ℝ)) := by
      simp only [L]; field_simp [hU.ne', hD_pos_int.ne']; ring
    rw [hrew]
    have hden_pos : 0 < 1000 * (UNIT : ℝ) + 1000 * (quicklogLo 1000 3 : ℝ) := by linarith
    have hgoal : (6001 : ℝ) / 2000 ≤
        (11 / 4 : ℝ) * (2 * ((608 : ℝ) / 1000) *
          ((1000 * (UNIT : ℝ) + 1000 * (quicklogLo 1000 3 : ℝ) - 1000 * (LOG2_HI : ℝ) - 6 * (UNIT : ℝ)) /
          (1000 * (UNIT : ℝ) + 1000 * (quicklogLo 1000 3 : ℝ)))) := by
      rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hden_pos]
      linarith
    linarith
  have hfin := mul_le_mul_of_nonneg_right hcoef he_pos.le
  linarith

end FranklUnionClosedEntropy
