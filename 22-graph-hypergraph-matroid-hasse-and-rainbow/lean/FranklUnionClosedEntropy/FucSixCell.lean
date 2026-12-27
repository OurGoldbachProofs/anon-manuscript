/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucRefinement
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace FranklUnionClosedEntropy

def cellOf (p : Fin 4 × Fin 4) : Fin 6 :=
  match p.1.val, p.2.val with
  | 0, 0 => 0
  | 1, 1 => 1
  | 1, 2 => 2
  | 2, 1 => 3
  | 2, 2 => 4
  | _, _ => 5

def cellBit (k : Fin 4) (c : Fin 6) : Bool :=
  decide (c.val ≠ 0 ∧ c.val ≠ k.val + 1)

lemma cellBit_cellOf {d f : Fin 4} (hc : isCompat d f = true) (k : Fin 4) :
    crossBit k d f = cellBit k (cellOf (d, f)) := by
  revert hc
  fin_cases d <;> fin_cases f <;> fin_cases k <;> decide

def swapMid {α : Type*} (t : Fin 4 → α) (s : Fin 4) : α :=
  match s.val with
  | 0 => t 0
  | 1 => t 2
  | 2 => t 1
  | _ => t 3

def B_cell (t v : Fin 4 → ℝ) (c : Fin 6) : ℝ :=
  match c.val with
  | 0 => t 0 * v 0
  | 1 => t 1 * v 1
  | 2 => t 1 * v 2
  | 3 => t 2 * v 1
  | 4 => t 2 * v 2
  | _ => t 3 * (v 1 + v 2 + v 3) + (t 1 + t 2) * v 3

lemma B_cell_pos {t v : Fin 4 → ℝ} (ht : ∀ s, 0 < t s) (hv : ∀ s, 0 < v s) (c : Fin 6) :
    0 < B_cell t v c := by
  have ht0 := ht 0; have ht1 := ht 1; have ht2 := ht 2; have ht3 := ht 3
  have hv0 := hv 0; have hv1 := hv 1; have hv2 := hv 2; have hv3 := hv 3
  fin_cases c <;> simp [B_cell] <;> positivity

lemma B_cell_eq_sum (t v : Fin 4 → ℝ) (c : Fin 6) :
    B_cell t v c = ∑ p : Fin 4 × Fin 4,
      if isCompat p.1 p.2 = true ∧ cellOf p = c then t p.1 * v p.2 else 0 := by
  rw [Fintype.sum_prod_type]
  fin_cases c
  · simp [Fin.sum_univ_four, B_cell, isCompat, cellOf]
  · simp [Fin.sum_univ_four, B_cell, isCompat, cellOf]
  · simp [Fin.sum_univ_four, B_cell, isCompat, cellOf]
  · simp [Fin.sum_univ_four, B_cell, isCompat, cellOf]
  · simp [Fin.sum_univ_four, B_cell, isCompat, cellOf]
  · simp [Fin.sum_univ_four, B_cell, isCompat, cellOf]; ring

def N_cell (R : Fin 6 → ℕ) (idx : Fin 6) : ℕ :=
  let n := R 0 + R 1 + R 2 + R 3 + R 4 + R 5
  let a := R 0 + R 1
  let b := R 0 + R 2
  let c := R 0 + R 3
  let d := R 0 + R 4
  let e := n - a
  let f := n - b
  let g := n - c
  let h := n - d
  match idx.val with
  | 0 => a * b * c * d
  | 1 => a * f * g * h
  | 2 => e * b * g * h
  | 3 => e * f * c * h
  | 4 => e * f * g * d
  | _ => e * f * g * h

def predFactor (r : Fin 4 → ℝ) (k : Fin 4) (c : Fin 6) : ℝ :=
  if cellBit k c = false then r k else 1 - r k

noncomputable def geomPred (r : Fin 4 → ℝ) (c : Fin 6) : ℝ :=
  (∏ k : Fin 4, predFactor r k c) ^ ((1 : ℝ) / 4)

lemma predFactor_nonneg {r : Fin 4 → ℝ} (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1) (k : Fin 4) (c : Fin 6) :
    0 ≤ predFactor r k c := by
  unfold predFactor; split_ifs <;> linarith [hr k]

lemma predFactor_pos {r : Fin 4 → ℝ} (hr : ∀ k, 0 < r k ∧ r k < 1) (k : Fin 4) (c : Fin 6) :
    0 < predFactor r k c := by
  unfold predFactor; split_ifs <;> linarith [hr k]

lemma geomPred_nonneg {r : Fin 4 → ℝ} (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1) (c : Fin 6) :
    0 ≤ geomPred r c :=
  Real.rpow_nonneg (Finset.prod_nonneg fun k _ => predFactor_nonneg hr k c) _

lemma geomPred_pos {r : Fin 4 → ℝ} (hr : ∀ k, 0 < r k ∧ r k < 1) (c : Fin 6) :
    0 < geomPred r c :=
  Real.rpow_pos_of_pos (Finset.prod_pos fun k _ => predFactor_pos hr k c) _

lemma geomPred_pow_four {r : Fin 4 → ℝ} (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1) (c : Fin 6) :
    geomPred r c ^ 4 = ∏ k : Fin 4, predFactor r k c := by
  unfold geomPred
  have hnn : 0 ≤ ∏ k : Fin 4, predFactor r k c :=
    Finset.prod_nonneg fun k _ => predFactor_nonneg hr k c
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

lemma log_geomPred_eq {r : Fin 4 → ℝ} {c : Fin 6}
    (hpos : ∀ k : Fin 4, 0 < predFactor r k c) :
    Real.log (geomPred r c) = (1 / 4 : ℝ) * ∑ k : Fin 4, Real.log (predFactor r k c) := by
  unfold geomPred
  have hprod : 0 < ∏ k : Fin 4, predFactor r k c := Finset.prod_pos fun k _ => hpos k
  rw [Real.log_rpow hprod, Real.log_prod fun k _ => (hpos k).ne']

def TableBound (t v : Fin 4 → ℝ) : Prop :=
  ∀ J : FinDist (Fin 4 × Fin 4),
    (∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0) →
    ∑ p : Fin 4 × Fin 4, J.p p * Real.log (t p.1 * v p.2) ≤ W_table J - J.ent

def PredBound (t v : Fin 4 → ℝ) : Prop :=
  ∀ r : Fin 4 → ℝ, (∀ k, 0 < r k ∧ r k < 1) →
    ∑ c : Fin 6, B_cell t v c * geomPred r c ≤ 1

lemma cross_entropy_ge_binEnt {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 < r) (hr1 : r < 1) :
    binEnt q ≤ -q * Real.log r - (1 - q) * Real.log (1 - r) :=
  binEnt_le_tangent hq0 hq1 hr0 hr1

lemma W_table_le_cross_entropy (J : FinDist (Fin 4 × Fin 4))
    (hcompat : ∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0)
    {r : Fin 4 → ℝ} (hr : ∀ k, 0 < r k ∧ r k < 1) :
    W_table J ≤ -∑ p : Fin 4 × Fin 4, J.p p * Real.log (geomPred r (cellOf p)) := by
  unfold W_table
  have hterm : ∀ k : Fin 4,
      J.H (fun p => crossBit k p.1 p.2) ≤
      -∑ p : Fin 4 × Fin 4, J.p p * Real.log (predFactor r k (cellOf p)) := by
    intro k
    rw [FinDist.H, FinDist.ent_bool]
    set q := (J.map (fun p => crossBit k p.1 p.2)).p false
    have hq0 : 0 ≤ q := (J.map _).nonneg false
    have hq1 : q ≤ 1 := (J.map _).le_one false
    have hce := cross_entropy_ge_binEnt hq0 hq1 (hr k).1 (hr k).2
    have hsum_ce : -q * Real.log (r k) - (1 - q) * Real.log (1 - r k) =
        -∑ p : Fin 4 × Fin 4, J.p p * Real.log (predFactor r k (cellOf p)) := by
      have h1mq : 1 - q = ∑ p : Fin 4 × Fin 4, if crossBit k p.1 p.2 = true then J.p p else 0 := by
        have htot : q + (J.map (fun p => crossBit k p.1 p.2)).p true = 1 := by
          have := (J.map (fun p => crossBit k p.1 p.2)).sum_eq_one
          simp only [Fintype.sum_bool, add_comm] at this; exact this
        have : 1 - q = (J.map (fun p => crossBit k p.1 p.2)).p true := by linarith
        rw [this]; rfl
      have hq_def : q = ∑ p : Fin 4 × Fin 4, if crossBit k p.1 p.2 = false then J.p p else 0 := rfl
      rw [h1mq, hq_def, neg_mul, Finset.sum_mul, Finset.sum_mul,
          ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hc : isCompat p.1 p.2 = true
      · simp only [cellBit_cellOf hc k]
        unfold predFactor
        cases cellBit k (cellOf p) <;> simp
      · have hnc : isCompat p.1 p.2 = false := Bool.eq_false_iff.mpr hc
        simp [hcompat p hnc]
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ => hterm k
  have hRHS : (1 / 4 : ℝ) * ∑ k : Fin 4,
      (-∑ p : Fin 4 × Fin 4, J.p p * Real.log (predFactor r k (cellOf p))) =
      -∑ p : Fin 4 × Fin 4, J.p p * Real.log (geomPred r (cellOf p)) := by
    rw [Finset.sum_neg_distrib, mul_neg, Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [log_geomPred_eq (fun k => predFactor_pos hr k (cellOf p)), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  linarith

theorem table_bound_imp_PredBound {t v : Fin 4 → ℝ}
    (ht : ∀ s, 0 < t s) (hv : ∀ s, 0 < v s) (hT : TableBound t v) : PredBound t v := by
  intro r hr
  set S : ℝ := ∑ c : Fin 6, B_cell t v c * geomPred r c
  have hS_pos : 0 < S := by
    have h0 : 0 < B_cell t v 0 * geomPred r 0 := mul_pos (B_cell_pos ht hv 0) (geomPred_pos hr 0)
    have hle : B_cell t v 0 * geomPred r 0 ≤ S :=
      Finset.single_le_sum
        (fun c _ => mul_nonneg (B_cell_pos ht hv c).le (geomPred_pos hr c).le) (Finset.mem_univ 0)
    linarith
  have hS_eq : ∑ p : Fin 4 × Fin 4,
      (if isCompat p.1 p.2 = true then t p.1 * v p.2 * geomPred r (cellOf p) else 0) = S := by
    have hsplit : ∀ p : Fin 4 × Fin 4,
        (if isCompat p.1 p.2 = true then t p.1 * v p.2 * geomPred r (cellOf p) else 0) =
        ∑ c : Fin 6, if isCompat p.1 p.2 = true ∧ cellOf p = c then
          t p.1 * v p.2 * geomPred r c else 0 := by
      intro p
      by_cases hc : isCompat p.1 p.2 = true
      · simp only [hc, true_and, ↓reduceIte]
        have : ∀ c : Fin 6, (if cellOf p = c then t p.1 * v p.2 * geomPred r c else 0) =
            if c = cellOf p then t p.1 * v p.2 * geomPred r (cellOf p) else 0 := by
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
  let J : FinDist (Fin 4 × Fin 4) :=
    { p := fun p => if isCompat p.1 p.2 = true then t p.1 * v p.2 * geomPred r (cellOf p) / S else 0
      nonneg := fun p => by
        split_ifs
        · exact div_nonneg (mul_nonneg (mul_nonneg (ht p.1).le (hv p.2).le) (geomPred_pos hr _).le) hS_pos.le
        · exact le_rfl
      sum_eq_one := by
        have hite : ∀ p : Fin 4 × Fin 4,
            (if isCompat p.1 p.2 = true then t p.1 * v p.2 * geomPred r (cellOf p) / S else 0) =
            (if isCompat p.1 p.2 = true then t p.1 * v p.2 * geomPred r (cellOf p) else 0) / S := by
          intro p; split_ifs <;> simp
        simp_rw [hite, ← Finset.sum_div, hS_eq, div_self hS_pos.ne'] }
  have hJ_compat : ∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0 := by
    intro p hnc; simp [J, hnc]
  have h1 := hT J hJ_compat
  have h2 := W_table_le_cross_entropy J hJ_compat hr
  have hent : -J.ent = ∑ p : Fin 4 × Fin 4, J.p p *
      (Real.log (t p.1 * v p.2) + Real.log (geomPred r (cellOf p)) - Real.log S) := by
    unfold FinDist.ent
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hc : isCompat p.1 p.2 = true
    · have hJp : J.p p = t p.1 * v p.2 * geomPred r (cellOf p) / S := by simp [J, hc]
      have htv : 0 < t p.1 * v p.2 := mul_pos (ht p.1) (hv p.2)
      have hg : 0 < geomPred r (cellOf p) := geomPred_pos hr _
      rw [Real.negMulLog, neg_mul, neg_neg]
      conv_lhs => rw [hJp]
      rw [Real.log_div (mul_pos htv hg).ne' hS_pos.ne', Real.log_mul htv.ne' hg.ne', ← hJp]
    · have hJp : J.p p = 0 := by simp [J, hc]
      simp [hJp]
  have hsum_expand : ∑ p : Fin 4 × Fin 4, J.p p *
      (Real.log (t p.1 * v p.2) + Real.log (geomPred r (cellOf p)) - Real.log S) =
      (∑ p : Fin 4 × Fin 4, J.p p * Real.log (t p.1 * v p.2)) +
      (∑ p : Fin 4 × Fin 4, J.p p * Real.log (geomPred r (cellOf p))) - Real.log S := by
    have : ∀ p : Fin 4 × Fin 4,
        J.p p * (Real.log (t p.1 * v p.2) + Real.log (geomPred r (cellOf p)) - Real.log S) =
        J.p p * Real.log (t p.1 * v p.2) + J.p p * Real.log (geomPred r (cellOf p)) -
          J.p p * Real.log S := fun _ => by ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, J.sum_eq_one, one_mul]
  have hlogS : Real.log S ≤ 0 := by linarith
  by_contra hgt
  have h1S : 1 < S := lt_of_not_ge hgt
  linarith [Real.log_pos h1S]

end FranklUnionClosedEntropy
