/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucSixCell

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 600000

namespace FranklUnionClosedEntropy

theorem PredBound_imp_table_bound {t v : Fin 4 → ℝ}
    (ht : ∀ s, 0 < t s) (hv : ∀ s, 0 < v s) (hP : PredBound t v) : TableBound t v := by
  intro J hcompat
  let q : Fin 4 → ℝ := fun k => (J.map (fun p => crossBit k p.1 p.2)).p false
  have hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1 := fun k => ⟨(J.map _).nonneg false, (J.map _).le_one false⟩

  have hsum_q : ∑ c : Fin 6, B_cell t v c * geomPred q c ≤ 1 := by
    let rε : ℝ → Fin 4 → ℝ := fun ε k => (1 - ε) * q k + ε * (1 / 2)
    let F : ℝ → ℝ := fun ε => ∑ c : Fin 6, B_cell t v c * geomPred (rε ε) c
    have hF_cont : Continuous F := by
      have hterm_cont : ∀ c : Fin 6, Continuous (fun ε => B_cell t v c * geomPred (rε ε) c) := by
        intro c
        refine continuous_const.mul ?_
        change Continuous (fun ε => geomPred (rε ε) c)
        unfold geomPred
        refine Continuous.rpow_const ?_ (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4))
        simp only [Fin.prod_univ_four]
        have hf : ∀ k : Fin 4, Continuous (fun ε => predFactor (rε ε) k c) := by
          intro k; unfold predFactor rε; split_ifs <;> fun_prop
        exact (((hf 0).mul (hf 1)).mul (hf 2)).mul (hf 3)
      have hF_eq : F = fun ε =>
          B_cell t v 0 * geomPred (rε ε) 0 + B_cell t v 1 * geomPred (rε ε) 1 +
          B_cell t v 2 * geomPred (rε ε) 2 + B_cell t v 3 * geomPred (rε ε) 3 +
          B_cell t v 4 * geomPred (rε ε) 4 + B_cell t v 5 * geomPred (rε ε) 5 := by
        funext ε; simp only [F, Fin.sum_univ_six]
      rw [hF_eq]
      exact (((((hterm_cont 0).add (hterm_cont 1)).add (hterm_cont 2)).add
        (hterm_cont 3)).add (hterm_cont 4)).add (hterm_cont 5)
    have hF0 : F 0 = ∑ c : Fin 6, B_cell t v c * geomPred q c := by
      simp [F, rε]
    rw [← hF0]
    have hle_pos : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, F ε ≤ 1 := by
      intro ε hε
      apply hP (rε ε)
      intro k
      rcases hq k with ⟨h0, h1⟩
      dsimp only [rε]
      constructor <;> nlinarith [hε.1, hε.2]
    have htend : Filter.Tendsto (fun n : ℕ => F (1 / ((n : ℝ) + 2))) Filter.atTop (nhds (F 0)) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
        have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (Filter.tendsto_add_atTop_nat 1)
        have heq : ((fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ fun a : ℕ => a + 1) =
            fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2) := by
          funext n; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
        rwa [heq] at hcomp
      exact (hF_cont.continuousAt.tendsto).comp h0
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun n => hle_pos _ ?_)
    constructor
    · positivity
    · have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (div_lt_one (by positivity)).mpr this

  have hfac_pos : ∀ p : Fin 4 × Fin 4, 0 < J.p p → ∀ k : Fin 4, 0 < predFactor q k (cellOf p) := by
    intro p hJp k
    have hc : isCompat p.1 p.2 = true := by
      by_contra h
      have h0 := hcompat p (Bool.eq_false_iff.mpr h)
      linarith
    have hbit := cellBit_cellOf hc k
    unfold predFactor
    split_ifs with hcb
    · have hcross : crossBit k p.1 p.2 = false := by rw [hbit, hcb]
      have hle : J.p p ≤ q k := by
        unfold q
        rw [FinDist.map_p_eq_sum_filter]
        exact Finset.single_le_sum (fun z _ => J.nonneg z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcross⟩)
      linarith
    · have hcb_t : cellBit k (cellOf p) = true := Bool.eq_true_of_not_eq_false hcb
      have hcross : crossBit k p.1 p.2 = true := by rw [hbit, hcb_t]
      have h1mq : 1 - q k = (J.map (fun p => crossBit k p.1 p.2)).p true := by
        have htot := (J.map (fun p => crossBit k p.1 p.2)).sum_eq_one
        simp only [Fintype.sum_bool, add_comm] at htot
        linarith
      have hle : J.p p ≤ 1 - q k := by
        rw [h1mq]
        rw [FinDist.map_p_eq_sum_filter]
        exact Finset.single_le_sum (fun z _ => J.nonneg z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcross⟩)
      linarith

  have hW_eq : W_table J =
      -∑ p : Fin 4 × Fin 4, if J.p p = 0 then 0 else J.p p * Real.log (geomPred q (cellOf p)) := by
    unfold W_table
    have hk_eq : ∀ k : Fin 4,
        J.H (fun p => crossBit k p.1 p.2) =
        -∑ p : Fin 4 × Fin 4, if J.p p = 0 then 0 else J.p p * Real.log (predFactor q k (cellOf p)) := by
      intro k
      rw [FinDist.H, FinDist.ent_bool, binEnt_eq]
      have h1mq : 1 - q k = (J.map (fun p => crossBit k p.1 p.2)).p true := by
        have htot := (J.map (fun p => crossBit k p.1 p.2)).sum_eq_one
        simp only [Fintype.sum_bool, add_comm] at htot; linarith
      change -q k * Real.log (q k) - (1 - q k) * Real.log (1 - q k) = _
      have hq_def : q k = ∑ p : Fin 4 × Fin 4, if crossBit k p.1 p.2 = false then J.p p else 0 := rfl
      have h1_def : 1 - q k = ∑ p : Fin 4 × Fin 4, if crossBit k p.1 p.2 = true then J.p p else 0 := by
        rw [h1mq]; rfl
      have hL_rew : -q k * Real.log (q k) - (1 - q k) * Real.log (1 - q k) =
          -(∑ p : Fin 4 × Fin 4, if crossBit k p.1 p.2 = false then J.p p else 0) * Real.log (q k) -
          (∑ p : Fin 4 × Fin 4, if crossBit k p.1 p.2 = true then J.p p else 0) * Real.log (1 - q k) :=
        congrArg₂ (· - ·) (congrArg (· * Real.log (q k)) (congrArg Neg.neg hq_def))
          (congrArg (· * Real.log (1 - q k)) h1_def)
      rw [hL_rew, neg_mul, Finset.sum_mul, Finset.sum_mul,
          ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hJp : J.p p = 0
      · simp [hJp]
      · have hpos : 0 < J.p p := lt_of_le_of_ne (J.nonneg p) (Ne.symm hJp)
        have hc : isCompat p.1 p.2 = true := by
          by_contra h; exact hJp (hcompat p (Bool.eq_false_iff.mpr h))
        simp only [cellBit_cellOf hc k]
        unfold predFactor
        cases cellBit k (cellOf p) <;> simp [hJp]
    simp_rw [hk_eq, Finset.sum_neg_distrib, mul_neg]
    congr 1
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hJp : J.p p = 0
    · simp [hJp]
    · have hpos : 0 < J.p p := lt_of_le_of_ne (J.nonneg p) (Ne.symm hJp)
      simp only [hJp, ↓reduceIte]
      rw [log_geomPred_eq (hfac_pos p hpos), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring

  have hpt : ∀ p : Fin 4 × Fin 4,
      (if J.p p = 0 then 0 else J.p p * Real.log (t p.1 * v p.2 * geomPred q (cellOf p) / J.p p)) ≤
      (if isCompat p.1 p.2 = true then t p.1 * v p.2 * geomPred q (cellOf p) else 0) - J.p p := by
    intro p
    by_cases hJp : J.p p = 0
    · simp only [hJp, ↓reduceIte, sub_zero]
      split_ifs
      · exact mul_nonneg (mul_nonneg (ht p.1).le (hv p.2).le) (geomPred_nonneg hq _)
      · exact le_rfl
    · have hpos : 0 < J.p p := lt_of_le_of_ne (J.nonneg p) (Ne.symm hJp)
      have hc : isCompat p.1 p.2 = true := by
        by_contra h; exact hJp (hcompat p (Bool.eq_false_iff.mpr h))
      simp only [hJp, hc, ↓reduceIte]
      have hg : 0 < geomPred q (cellOf p) :=
        Real.rpow_pos_of_pos (Finset.prod_pos fun k _ => hfac_pos p hpos k) _
      have harg : 0 < t p.1 * v p.2 * geomPred q (cellOf p) / J.p p :=
        div_pos (mul_pos (mul_pos (ht p.1) (hv p.2)) hg) hpos
      have hlog := Real.log_le_sub_one_of_pos harg
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hR : J.p p * (t p.1 * v p.2 * geomPred q (cellOf p) / J.p p - 1) =
          t p.1 * v p.2 * geomPred q (cellOf p) - J.p p := by field_simp [hpos.ne']
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun p _ => hpt p
  have hRHS_eq : ∑ p : Fin 4 × Fin 4,
      ((if isCompat p.1 p.2 = true then t p.1 * v p.2 * geomPred q (cellOf p) else 0) - J.p p) =
      (∑ c : Fin 6, B_cell t v c * geomPred q c) - 1 := by
    rw [Finset.sum_sub_distrib, J.sum_eq_one]
    congr 1
    have hsplit : ∀ p : Fin 4 × Fin 4,
        (if isCompat p.1 p.2 = true then t p.1 * v p.2 * geomPred q (cellOf p) else 0) =
        ∑ c : Fin 6, if isCompat p.1 p.2 = true ∧ cellOf p = c then
          t p.1 * v p.2 * geomPred q c else 0 := by
      intro p
      by_cases hc : isCompat p.1 p.2 = true
      · simp only [hc, true_and, ↓reduceIte]
        have : ∀ c : Fin 6, (if cellOf p = c then t p.1 * v p.2 * geomPred q c else 0) =
            if c = cellOf p then t p.1 * v p.2 * geomPred q (cellOf p) else 0 := by
          intro c
          by_cases h : c = cellOf p
          · subst h; simp
          · simp [h, Ne.symm h]
        simp_rw [this]; simp
      · simp [hc]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [B_cell_eq_sum t v c, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
  have hLHS_eq : ∑ p : Fin 4 × Fin 4,
      (if J.p p = 0 then 0 else J.p p * Real.log (t p.1 * v p.2 * geomPred q (cellOf p) / J.p p)) =
      (∑ p : Fin 4 × Fin 4, J.p p * Real.log (t p.1 * v p.2)) - W_table J + J.ent := by
    rw [hW_eq, FinDist.ent]
    have hsplit : ∀ p : Fin 4 × Fin 4,
        (if J.p p = 0 then 0 else J.p p * Real.log (t p.1 * v p.2 * geomPred q (cellOf p) / J.p p)) =
        J.p p * Real.log (t p.1 * v p.2) +
        (if J.p p = 0 then 0 else J.p p * Real.log (geomPred q (cellOf p))) +
        Real.negMulLog (J.p p) := by
      intro p
      by_cases hJp : J.p p = 0
      · simp [hJp]
      · have hpos : 0 < J.p p := lt_of_le_of_ne (J.nonneg p) (Ne.symm hJp)
        have htv : 0 < t p.1 * v p.2 := mul_pos (ht p.1) (hv p.2)
        have hg : 0 < geomPred q (cellOf p) :=
          Real.rpow_pos_of_pos (Finset.prod_pos fun k _ => hfac_pos p hpos k) _
        simp only [hJp, ↓reduceIte]
        rw [Real.log_div (mul_pos htv hg).ne' hpos.ne', Real.log_mul htv.ne' hg.ne', Real.negMulLog]
        ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    ring
  linarith

lemma grouped_sixcell_kl {t v : Fin 4 → ℝ}
    (ht : ∀ s, 0 < t s) (hv : ∀ s, 0 < v s) (J : FinDist (Fin 4 × Fin 4))
    (hcompat : ∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0) :
    let P : Fin 6 → ℝ := fun c => ∑ p : Fin 4 × Fin 4, if cellOf p = c then J.p p else 0
    (∑ c : Fin 6, if P c = 0 then 0 else P c * Real.log (P c / B_cell t v c)) ≤
      -J.ent - ∑ p : Fin 4 × Fin 4, J.p p * Real.log (t p.1 * v p.2) := by
  intro P

  let Compat := { p : Fin 4 × Fin 4 // isCompat p.1 p.2 = true }
  have hgrp := FinDist.log_sum_grouped (α := Compat) (β := Fin 6)
    (fun x => J.p x.1) (fun x => t x.1.1 * v x.1.2) (fun x => cellOf x.1)
    (fun x => J.nonneg x.1) (fun x => mul_pos (ht x.1.1) (hv x.1.2))
  have hP_eq : ∀ c : Fin 6,
      (∑ x : Compat, if cellOf x.1 = c then J.p x.1 else 0) = P c := by
    intro c
    dsimp only [P]
    rw [← Fintype.sum_subtype_add_sum_subtype (p := fun p : Fin 4 × Fin 4 => isCompat p.1 p.2 = true)]
    have hzero : ∑ x : { p : Fin 4 × Fin 4 // ¬ isCompat p.1 p.2 = true },
        (if cellOf x.1 = c then J.p x.1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hnc : isCompat x.1.1 x.1.2 = false := Bool.eq_false_iff.mpr x.2
      simp [hcompat x.1 hnc]
    rw [hzero, add_zero]
  have hB_eq : ∀ c : Fin 6,
      (∑ x : Compat, if cellOf x.1 = c then t x.1.1 * v x.1.2 else 0) = B_cell t v c := by
    intro c
    rw [B_cell_eq_sum t v c]
    rw [← Fintype.sum_subtype_add_sum_subtype (p := fun p : Fin 4 × Fin 4 => isCompat p.1 p.2 = true)]
    have hzero : ∑ x : { p : Fin 4 × Fin 4 // ¬ isCompat p.1 p.2 = true },
        (if isCompat x.1.1 x.1.2 = true ∧ cellOf x.1 = c then t x.1.1 * v x.1.2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => by simp [x.2]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun x _ => by simp [x.2]
  have hRHS_eq : (∑ x : Compat, if J.p x.1 = 0 then 0 else J.p x.1 * Real.log (J.p x.1 / (t x.1.1 * v x.1.2))) =
      -J.ent - ∑ p : Fin 4 × Fin 4, J.p p * Real.log (t p.1 * v p.2) := by
    have hfull : ∑ p : Fin 4 × Fin 4, (if J.p p = 0 then 0 else J.p p * Real.log (J.p p / (t p.1 * v p.2))) =
        ∑ x : Compat, if J.p x.1 = 0 then 0 else J.p x.1 * Real.log (J.p x.1 / (t x.1.1 * v x.1.2)) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (p := fun p : Fin 4 × Fin 4 => isCompat p.1 p.2 = true)]
      have hzero : ∑ x : { p : Fin 4 × Fin 4 // ¬ isCompat p.1 p.2 = true },
          (if J.p x.1 = 0 then 0 else J.p x.1 * Real.log (J.p x.1 / (t x.1.1 * v x.1.2))) = 0 := by
        refine Finset.sum_eq_zero fun x _ => by simp [hcompat x.1 (Bool.eq_false_iff.mpr x.2)]
      rw [hzero, add_zero]
    rw [← hfull, FinDist.ent, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hJp : J.p p = 0
    · simp [hJp]
    · have hpos : 0 < J.p p := lt_of_le_of_ne (J.nonneg p) (Ne.symm hJp)
      have htv : 0 < t p.1 * v p.2 := mul_pos (ht p.1) (hv p.2)
      simp only [hJp, ↓reduceIte, Real.log_div hpos.ne' htv.ne', Real.negMulLog]
      ring
  simp only [hP_eq, hB_eq, hRHS_eq] at hgrp
  exact hgrp

end FranklUnionClosedEntropy
