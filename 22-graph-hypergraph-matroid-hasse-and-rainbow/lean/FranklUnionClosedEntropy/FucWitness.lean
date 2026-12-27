/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucShortcut

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 1600000

namespace FranklUnionClosedEntropy

theorem sixcell_witness_imp_PredBound {t v : Fin 4 → ℝ}
    (ht : ∀ s, 0 < t s) (hv : ∀ s, 0 < v s)
    (R : Fin 6 → ℕ) (hR : ∀ c, 0 < R c)
    (hwit : ∀ c : Fin 6, B_cell t v c ^ 4 * (N_cell R c : ℝ) ≤ (R c : ℝ) ^ 4) :
    PredBound t v := by
  apply table_bound_imp_PredBound ht hv
  intro J hcompat
  have hkl := grouped_sixcell_kl ht hv J hcompat
  set P : Fin 6 → ℝ := fun c => ∑ p : Fin 4 × Fin 4, if cellOf p = c then J.p p else 0
  have hP_nn : ∀ c, 0 ≤ P c := fun c =>
    Finset.sum_nonneg fun p _ => by split_ifs; exact J.nonneg p; exact le_rfl
  set nR : ℕ := R 0 + R 1 + R 2 + R 3 + R 4 + R 5
  have hnR_pos : (0 : ℝ) < (nR : ℝ) := by
    have : 0 < nR := by have := hR 0; omega
    exact Nat.cast_pos.mpr this
  let ρ : Fin 6 → ℝ := fun c => (R c : ℝ) / (nR : ℝ)
  have hρ_pos : ∀ c, 0 < ρ c := fun c => div_pos (Nat.cast_pos.mpr (hR c)) hnR_pos
  have hρ_sum : ∑ c : Fin 6, ρ c = 1 := by
    simp only [ρ, ← Finset.sum_div, Fin.sum_univ_six]
    have hnum : (R 0 : ℝ) + (R 1 : ℝ) + (R 2 : ℝ) + (R 3 : ℝ) + (R 4 : ℝ) + (R 5 : ℝ) = (nR : ℝ) := by
      simp only [nR]; push_cast; ring
    rw [hnum, div_self hnR_pos.ne']

  let q : Fin 4 → ℝ := fun k => ∑ c : Fin 6, if cellBit k c = false then ρ c else 0
  have hq_vals :
      q 0 = ((R 0 + R 1 : ℕ) : ℝ) / (nR : ℝ) ∧
      q 1 = ((R 0 + R 2 : ℕ) : ℝ) / (nR : ℝ) ∧
      q 2 = ((R 0 + R 3 : ℕ) : ℝ) / (nR : ℝ) ∧
      q 3 = ((R 0 + R 4 : ℕ) : ℝ) / (nR : ℝ) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp [q, Fin.sum_univ_six, cellBit, ρ]; ring
  have h1mq_vals :
      1 - q 0 = ((nR - (R 0 + R 1) : ℕ) : ℝ) / (nR : ℝ) ∧
      1 - q 1 = ((nR - (R 0 + R 2) : ℕ) : ℝ) / (nR : ℝ) ∧
      1 - q 2 = ((nR - (R 0 + R 3) : ℕ) : ℝ) / (nR : ℝ) ∧
      1 - q 3 = ((nR - (R 0 + R 4) : ℕ) : ℝ) / (nR : ℝ) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hq_vals.1, Nat.cast_sub (by omega : R 0 + R 1 ≤ nR)]; field_simp [hnR_pos.ne']
    · rw [hq_vals.2.1, Nat.cast_sub (by omega : R 0 + R 2 ≤ nR)]; field_simp [hnR_pos.ne']
    · rw [hq_vals.2.2.1, Nat.cast_sub (by omega : R 0 + R 3 ≤ nR)]; field_simp [hnR_pos.ne']
    · rw [hq_vals.2.2.2, Nat.cast_sub (by omega : R 0 + R 4 ≤ nR)]; field_simp [hnR_pos.ne']
  have hq_bounds : ∀ k : Fin 4, 0 < q k ∧ q k < 1 := by
    intro k
    have h0 := hR 0; have h1 := hR 1; have h2 := hR 2
    have h3 := hR 3; have h4 := hR 4; have h5 := hR 5
    fin_cases k
    · change 0 < q 0 ∧ q 0 < 1
      rw [hq_vals.1]; constructor
      · positivity
      · rw [div_lt_one hnR_pos]; exact_mod_cast (by omega : R 0 + R 1 < nR)
    · change 0 < q 1 ∧ q 1 < 1
      rw [hq_vals.2.1]; constructor
      · positivity
      · rw [div_lt_one hnR_pos]; exact_mod_cast (by omega : R 0 + R 2 < nR)
    · change 0 < q 2 ∧ q 2 < 1
      rw [hq_vals.2.2.1]; constructor
      · positivity
      · rw [div_lt_one hnR_pos]; exact_mod_cast (by omega : R 0 + R 3 < nR)
    · change 0 < q 3 ∧ q 3 < 1
      rw [hq_vals.2.2.2]; constructor
      · positivity
      · rw [div_lt_one hnR_pos]; exact_mod_cast (by omega : R 0 + R 4 < nR)

  have hgeom4 : ∀ c : Fin 6, geomPred q c ^ 4 = (N_cell R c : ℝ) / (nR : ℝ) ^ 4 := by
    intro c
    rw [geomPred_pow_four (fun k => ⟨(hq_bounds k).1.le, (hq_bounds k).2.le⟩), Fin.prod_univ_four]
    fin_cases c <;> dsimp only
    · change predFactor q 0 0 * predFactor q 1 0 * predFactor q 2 0 * predFactor q 3 0 = (N_cell R 0 : ℝ) / (nR : ℝ) ^ 4
      have hpf : predFactor q 0 0 * predFactor q 1 0 * predFactor q 2 0 * predFactor q 3 0 =
          q 0 * q 1 * q 2 * q 3 := by simp [predFactor, cellBit]
      rw [hpf, hq_vals.1, hq_vals.2.1, hq_vals.2.2.1, hq_vals.2.2.2]
      change _ = (((R 0 + R 1) * (R 0 + R 2) * (R 0 + R 3) * (R 0 + R 4) : ℕ) : ℝ) / (nR : ℝ) ^ 4
      simp only [Nat.cast_mul]; ring
    · change predFactor q 0 1 * predFactor q 1 1 * predFactor q 2 1 * predFactor q 3 1 = (N_cell R 1 : ℝ) / (nR : ℝ) ^ 4
      have hpf : predFactor q 0 1 * predFactor q 1 1 * predFactor q 2 1 * predFactor q 3 1 =
          q 0 * (1 - q 1) * (1 - q 2) * (1 - q 3) := by simp [predFactor, cellBit]
      rw [hpf, h1mq_vals.2.1, h1mq_vals.2.2.1, h1mq_vals.2.2.2, hq_vals.1]
      change _ = (((R 0 + R 1) * (nR - (R 0 + R 2)) * (nR - (R 0 + R 3)) * (nR - (R 0 + R 4)) : ℕ) : ℝ) / (nR : ℝ) ^ 4
      simp only [Nat.cast_mul]; ring
    · change predFactor q 0 2 * predFactor q 1 2 * predFactor q 2 2 * predFactor q 3 2 = (N_cell R 2 : ℝ) / (nR : ℝ) ^ 4
      have hpf : predFactor q 0 2 * predFactor q 1 2 * predFactor q 2 2 * predFactor q 3 2 =
          (1 - q 0) * q 1 * (1 - q 2) * (1 - q 3) := by simp [predFactor, cellBit]
      rw [hpf, h1mq_vals.1, h1mq_vals.2.2.1, h1mq_vals.2.2.2, hq_vals.2.1]
      change _ = (((nR - (R 0 + R 1)) * (R 0 + R 2) * (nR - (R 0 + R 3)) * (nR - (R 0 + R 4)) : ℕ) : ℝ) / (nR : ℝ) ^ 4
      simp only [Nat.cast_mul]; ring
    · change predFactor q 0 3 * predFactor q 1 3 * predFactor q 2 3 * predFactor q 3 3 = (N_cell R 3 : ℝ) / (nR : ℝ) ^ 4
      have hpf : predFactor q 0 3 * predFactor q 1 3 * predFactor q 2 3 * predFactor q 3 3 =
          (1 - q 0) * (1 - q 1) * q 2 * (1 - q 3) := by simp [predFactor, cellBit]
      rw [hpf, h1mq_vals.1, h1mq_vals.2.1, h1mq_vals.2.2.2, hq_vals.2.2.1]
      change _ = (((nR - (R 0 + R 1)) * (nR - (R 0 + R 2)) * (R 0 + R 3) * (nR - (R 0 + R 4)) : ℕ) : ℝ) / (nR : ℝ) ^ 4
      simp only [Nat.cast_mul]; ring
    · change predFactor q 0 4 * predFactor q 1 4 * predFactor q 2 4 * predFactor q 3 4 = (N_cell R 4 : ℝ) / (nR : ℝ) ^ 4
      have hpf : predFactor q 0 4 * predFactor q 1 4 * predFactor q 2 4 * predFactor q 3 4 =
          (1 - q 0) * (1 - q 1) * (1 - q 2) * q 3 := by simp [predFactor, cellBit]
      rw [hpf, h1mq_vals.1, h1mq_vals.2.1, h1mq_vals.2.2.1, hq_vals.2.2.2]
      change _ = (((nR - (R 0 + R 1)) * (nR - (R 0 + R 2)) * (nR - (R 0 + R 3)) * (R 0 + R 4) : ℕ) : ℝ) / (nR : ℝ) ^ 4
      simp only [Nat.cast_mul]; ring
    · change predFactor q 0 5 * predFactor q 1 5 * predFactor q 2 5 * predFactor q 3 5 = (N_cell R 5 : ℝ) / (nR : ℝ) ^ 4
      have hpf : predFactor q 0 5 * predFactor q 1 5 * predFactor q 2 5 * predFactor q 3 5 =
          (1 - q 0) * (1 - q 1) * (1 - q 2) * (1 - q 3) := by simp [predFactor, cellBit]
      rw [hpf, h1mq_vals.1, h1mq_vals.2.1, h1mq_vals.2.2.1, h1mq_vals.2.2.2]
      change _ = (((nR - (R 0 + R 1)) * (nR - (R 0 + R 2)) * (nR - (R 0 + R 3)) * (nR - (R 0 + R 4)) : ℕ) : ℝ) / (nR : ℝ) ^ 4
      simp only [Nat.cast_mul]; ring

  have hBg_le_ρ : ∀ c : Fin 6, B_cell t v c * geomPred q c ≤ ρ c := by
    intro c
    have hpow : (B_cell t v c * geomPred q c) ^ 4 ≤ (ρ c) ^ 4 := by
      rw [mul_pow, hgeom4 c]
      simp only [ρ, div_pow]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hwit c) (by positivity)
    have hL_nn : 0 ≤ B_cell t v c * geomPred q c :=
      mul_nonneg (B_cell_pos ht hv c).le (geomPred_pos hq_bounds c).le
    have hR_nn : 0 ≤ ρ c := (hρ_pos c).le
    by_contra hgt
    have hlt : ρ c < B_cell t v c * geomPred q c := lt_of_not_ge hgt
    have : (ρ c) ^ 4 < (B_cell t v c * geomPred q c) ^ 4 := pow_lt_pow_left₀ hlt hR_nn (by norm_num)
    linarith

  have hdp : ∀ k : Fin 4,
      (-∑ c : Fin 6, P c * Real.log (predFactor q k c)) -
      (∑ c : Fin 6, if P c = 0 then 0 else P c * Real.log (P c / ρ c)) ≤
      J.H (fun p => crossBit k p.1 p.2) := by
    intro k
    have hgrp := FinDist.log_sum_grouped (α := Fin 6) (β := Bool)
      P ρ (cellBit k) hP_nn hρ_pos
    have hPk_f : (∑ c : Fin 6, if cellBit k c = false then P c else 0) =
        (J.map (fun p => crossBit k p.1 p.2)).p false := by
      simp only [P, FinDist.map]
      have hpush : ∀ c : Fin 6, (if cellBit k c = false then ∑ p : Fin 4 × Fin 4, if cellOf p = c then J.p p else 0 else 0) =
          ∑ p : Fin 4 × Fin 4, if cellBit k c = false then (if cellOf p = c then J.p p else 0) else 0 := by
        intro c; split_ifs <;> simp
      simp_rw [hpush]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hcoll : ∑ c : Fin 6, (if cellBit k c = false then if cellOf p = c then J.p p else 0 else 0) =
          if cellBit k (cellOf p) = false then J.p p else 0 := by
        have : ∀ c : Fin 6, (if cellBit k c = false then if cellOf p = c then J.p p else 0 else 0) =
            if c = cellOf p then if cellBit k (cellOf p) = false then J.p p else 0 else 0 := by
          intro c
          by_cases h : c = cellOf p
          · subst h; simp
          · simp [h, Ne.symm h]
        simp_rw [this]; simp
      rw [hcoll]
      by_cases hc : isCompat p.1 p.2 = true
      · simp only [cellBit_cellOf hc k]
      · simp [hcompat p (Bool.eq_false_iff.mpr hc)]
    have hPk_t : (∑ c : Fin 6, if cellBit k c = true then P c else 0) =
        (J.map (fun p => crossBit k p.1 p.2)).p true := by
      simp only [P, FinDist.map]
      have hpush : ∀ c : Fin 6, (if cellBit k c = true then ∑ p : Fin 4 × Fin 4, if cellOf p = c then J.p p else 0 else 0) =
          ∑ p : Fin 4 × Fin 4, if cellBit k c = true then (if cellOf p = c then J.p p else 0) else 0 := by
        intro c; split_ifs <;> simp
      simp_rw [hpush]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hcoll : ∑ c : Fin 6, (if cellBit k c = true then if cellOf p = c then J.p p else 0 else 0) =
          if cellBit k (cellOf p) = true then J.p p else 0 := by
        have : ∀ c : Fin 6, (if cellBit k c = true then if cellOf p = c then J.p p else 0 else 0) =
            if c = cellOf p then if cellBit k (cellOf p) = true then J.p p else 0 else 0 := by
          intro c
          by_cases h : c = cellOf p
          · subst h; simp
          · simp [h, Ne.symm h]
        simp_rw [this]; simp
      rw [hcoll]
      by_cases hc : isCompat p.1 p.2 = true
      · simp only [cellBit_cellOf hc k]
      · simp [hcompat p (Bool.eq_false_iff.mpr hc)]
    have hρk_f : (∑ c : Fin 6, if cellBit k c = false then ρ c else 0) = q k := rfl
    have hρk_t : (∑ c : Fin 6, if cellBit k c = true then ρ c else 0) = 1 - q k := by
      have : (∑ c : Fin 6, if cellBit k c = false then ρ c else 0) +
             (∑ c : Fin 6, if cellBit k c = true then ρ c else 0) = ∑ c : Fin 6, ρ c := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => by cases cellBit k c <;> simp
      linarith [hρ_sum]
    rw [Fintype.sum_bool] at hgrp
    simp only [hPk_f, hPk_t, hρk_f, hρk_t] at hgrp
    set pf := (J.map (fun p => crossBit k p.1 p.2)).p false
    set pt := (J.map (fun p => crossBit k p.1 p.2)).p true
    have hpf_nn : 0 ≤ pf := (J.map _).nonneg false
    have hpt_nn : 0 ≤ pt := (J.map _).nonneg true
    have hcross : ∑ c : Fin 6, P c * Real.log (predFactor q k c) =
        pf * Real.log (q k) + pt * Real.log (1 - q k) := by
      rw [← hPk_f, ← hPk_t, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by
        unfold predFactor; cases cellBit k c <;> simp
    have hpf_id : (if pf = 0 then 0 else pf * Real.log (pf / q k)) =
        -Real.negMulLog pf - pf * Real.log (q k) := by
      by_cases h0 : pf = 0
      · simp [h0]
      · have hpos : 0 < pf := lt_of_le_of_ne hpf_nn (Ne.symm h0)
        simp only [h0, ↓reduceIte, Real.log_div hpos.ne' (hq_bounds k).1.ne', Real.negMulLog]; ring
    have hpt_id : (if pt = 0 then 0 else pt * Real.log (pt / (1 - q k))) =
        -Real.negMulLog pt - pt * Real.log (1 - q k) := by
      by_cases h0 : pt = 0
      · simp [h0]
      · have hpos : 0 < pt := lt_of_le_of_ne hpt_nn (Ne.symm h0)
        have h1q : 0 < 1 - q k := by linarith [(hq_bounds k).2]
        simp only [h0, ↓reduceIte, Real.log_div hpos.ne' h1q.ne', Real.negMulLog]; ring
    have hH : J.H (fun p => crossBit k p.1 p.2) = Real.negMulLog pf + Real.negMulLog pt := by
      unfold FinDist.H FinDist.ent
      rw [Fintype.sum_bool, add_comm]
    rw [hcross, hH]
    rw [hpf_id, hpt_id] at hgrp
    linarith

  have hW_ge : (-∑ c : Fin 6, P c * Real.log (geomPred q c)) -
      (∑ c : Fin 6, if P c = 0 then 0 else P c * Real.log (P c / ρ c)) ≤ W_table J := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ => hdp k
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat] at hsum
    have hgeom_sum : ∑ k : Fin 4, (-∑ c : Fin 6, P c * Real.log (predFactor q k c)) =
        4 * (-∑ c : Fin 6, P c * Real.log (geomPred q c)) := by
      rw [Finset.sum_neg_distrib, mul_neg, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [log_geomPred_eq (fun k => predFactor_pos hq_bounds k c), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    unfold W_table
    linarith
  have hcancel : 0 ≤ (∑ c : Fin 6, if P c = 0 then 0 else P c * Real.log (P c / B_cell t v c)) -
      (∑ c : Fin 6, if P c = 0 then 0 else P c * Real.log (P c / ρ c)) -
      ∑ c : Fin 6, P c * Real.log (geomPred q c) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun c _ => ?_
    by_cases hPc : P c = 0
    · simp [hPc]
    · have hpos : 0 < P c := lt_of_le_of_ne (hP_nn c) (Ne.symm hPc)
      have hB : 0 < B_cell t v c := B_cell_pos ht hv c
      have hρ : 0 < ρ c := hρ_pos c
      have hg : 0 < geomPred q c := geomPred_pos hq_bounds c
      simp only [hPc, ↓reduceIte]
      have hrew : P c * Real.log (P c / B_cell t v c) - P c * Real.log (P c / ρ c) -
          P c * Real.log (geomPred q c) =
          P c * Real.log (ρ c / (B_cell t v c * geomPred q c)) := by
        rw [Real.log_div hpos.ne' hB.ne', Real.log_div hpos.ne' hρ.ne',
            Real.log_div hρ.ne' (mul_pos hB hg).ne', Real.log_mul hB.ne' hg.ne']
        ring
      rw [hrew]
      exact mul_nonneg hpos.le (Real.log_nonneg ((one_le_div (mul_pos hB hg)).mpr (hBg_le_ρ c)))
  linarith

end FranklUnionClosedEntropy
