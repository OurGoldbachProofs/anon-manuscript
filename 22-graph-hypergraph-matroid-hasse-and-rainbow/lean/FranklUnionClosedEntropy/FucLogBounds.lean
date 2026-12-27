/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucDirectedLog

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace FranklUnionClosedEntropy

lemma zpow_two_rel (a b : ℕ) (k0 : ℤ) (hb : (b : ℝ) ≠ 0) :
    (((if k0 < 0 then a * 2 ^ k0.natAbs else a : ℕ) : ℝ) /
      ((if k0 < 0 then b else b * 2 ^ k0.natAbs : ℕ) : ℝ)) * (2 : ℝ) ^ k0 =
      (a : ℝ) / (b : ℝ) := by
  by_cases hlt : k0 < 0
  · simp only [hlt, ↓reduceIte]
    have hpow : (2 : ℝ) ^ k0 = ((2 : ℝ) ^ k0.natAbs)⁻¹ := by
      have hk : k0 = -(k0.natAbs : ℤ) := by omega
      conv_lhs => rw [hk]
      rw [zpow_neg, zpow_natCast]
    rw [hpow]
    push_cast
    have h2 : ((2 : ℝ) ^ k0.natAbs) ≠ 0 := by positivity
    field_simp [hb, h2]
  · simp only [hlt, ↓reduceIte]
    have hpow : (2 : ℝ) ^ k0 = (2 : ℝ) ^ k0.natAbs := by
      have hk : k0 = (k0.natAbs : ℤ) := by omega
      conv_lhs => rw [hk]
      rw [zpow_natCast]
    rw [hpow]
    push_cast
    have h2 : ((2 : ℝ) ^ k0.natAbs) ≠ 0 := by positivity
    field_simp [hb, h2]

lemma zpow_two_step (a1 b1 : ℕ) (k0 : ℤ) :
    (((if a1 < b1 then 2 * a1 else a1 : ℕ) : ℝ) / (b1 : ℝ)) *
      (2 : ℝ) ^ (if a1 < b1 then k0 - 1 else k0) =
    ((a1 : ℝ) / (b1 : ℝ)) * (2 : ℝ) ^ k0 := by
  split_ifs
  · rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    push_cast; ring
  · rfl

lemma sq_div_two_le_ceil (t U : ℕ) (hU : 0 < U) :
    ((t : ℝ) / (U : ℝ)) ^ 2 / 2 ≤ (((t * t + 2 * U - 1) / (2 * U) : ℕ) : ℝ) / (U : ℝ) := by
  have hceil : t * t ≤ ((t * t + 2 * U - 1) / (2 * U)) * (2 * U) := by
    have hpos : 0 < 2 * U := by omega
    have := Nat.lt_div_mul_add (a := t * t + 2 * U - 1) hpos
    omega
  have hceilR : (t : ℝ) * (t : ℝ) ≤
      (((t * t + 2 * U - 1) / (2 * U) : ℕ) : ℝ) * (2 * (U : ℝ)) := by
    exact_mod_cast hceil
  have hUR : (0 : ℝ) < (U : ℝ) := Nat.cast_pos (α := ℝ).mpr hU
  have h2U : (0 : ℝ) < (U : ℝ) ^ 2 * 2 := by positivity
  rw [div_pow, div_div, div_le_div_iff₀ h2U hUR]
  nlinarith

lemma combine_quicklog (L : ℕ) (K : ℤ) (t t2 U : ℕ) (A B C : ℝ)
    (hA : (L : ℝ) / (U : ℝ) ≤ A) (hB : (K : ℝ) / (U : ℝ) ≤ B)
    (hC : ((t : ℝ) - (t2 : ℝ)) / (U : ℝ) ≤ C) :
    (((L : ℤ) + K + (t : ℤ) - (t2 : ℤ) : ℤ) : ℝ) / (U : ℝ) ≤ A + B + C := by
  push_cast
  have h : ((L : ℝ) + (K : ℝ) + (t : ℝ) - (t2 : ℝ)) / (U : ℝ) =
      (L : ℝ) / (U : ℝ) + (K : ℝ) / (U : ℝ) + ((t : ℝ) - (t2 : ℝ)) / (U : ℝ) := by ring
  rw [h]; linarith

theorem quicklogLo_le_log {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((quicklogLo a b : ℤ) : ℝ) / (UNIT : ℝ) ≤ Real.log ((a : ℝ) / (b : ℝ)) := by
  unfold quicklogLo
  dsimp only
  set k0 : ℤ := (Nat.log2 a : ℤ) - (Nat.log2 b : ℤ)
  set a1 : ℕ := if k0 < 0 then a * 2 ^ k0.natAbs else a
  set b1 : ℕ := if k0 < 0 then b else b * 2 ^ k0.natAbs
  set a2 : ℕ := if a1 < b1 then 2 * a1 else a1
  set k : ℤ := if a1 < b1 then k0 - 1 else k0
  set j : ℕ := (a2 * 128) / b1
  set v : ℕ := j * b1
  set t : ℕ := ((a2 * 128 - v) * UNIT) / v
  set t2 : ℕ := (t * t + 2 * UNIT - 1) / (2 * UNIT)
  set kterm : ℤ := if 0 ≤ k then k * (LOG2_LO : ℤ) else k * (LOG2_HI : ℤ)
  have ha_lo : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha.ne'
  have ha_hi : a < 2 ^ (Nat.log2 a + 1) := (Nat.log2_lt ha.ne').mp (Nat.lt_succ_self _)
  have hb_lo : 2 ^ Nat.log2 b ≤ b := Nat.log2_self_le hb.ne'
  have hb_hi : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb.ne').mp (Nat.lt_succ_self _)
  have hb1_pos : 0 < b1 := by
    dsimp only [b1]; split_ifs <;> positivity
  have ha1_pos : 0 < a1 := by
    dsimp only [a1]; split_ifs <;> positivity
  have hratio1 : b1 < 2 * a1 ∧ a1 < 2 * b1 := by
    dsimp only [a1, b1, k0]
    by_cases hlt : (Nat.log2 a : ℤ) - (Nat.log2 b : ℤ) < 0
    · have hna : Nat.log2 a < Nat.log2 b := by omega
      have habs : ((Nat.log2 a : ℤ) - (Nat.log2 b : ℤ)).natAbs = Nat.log2 b - Nat.log2 a := by omega
      simp only [hlt, ↓reduceIte, habs]
      constructor
      · calc b < 2 ^ (Nat.log2 b + 1) := hb_hi
          _ = 2 * (2 ^ Nat.log2 a * 2 ^ (Nat.log2 b - Nat.log2 a)) := by
              rw [← pow_add, Nat.add_sub_cancel' hna.le, pow_succ']
          _ ≤ 2 * (a * 2 ^ (Nat.log2 b - Nat.log2 a)) := by gcongr
      · calc a * 2 ^ (Nat.log2 b - Nat.log2 a)
            < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b - Nat.log2 a) := by gcongr
          _ = 2 * 2 ^ Nat.log2 b := by
              rw [pow_succ', mul_assoc, ← pow_add, Nat.add_sub_cancel' hna.le]
          _ ≤ 2 * b := by gcongr
    · have hnb : Nat.log2 b ≤ Nat.log2 a := by omega
      have habs : ((Nat.log2 a : ℤ) - (Nat.log2 b : ℤ)).natAbs = Nat.log2 a - Nat.log2 b := by omega
      simp only [hlt, ↓reduceIte, habs]
      constructor
      · calc b * 2 ^ (Nat.log2 a - Nat.log2 b)
            < 2 ^ (Nat.log2 b + 1) * 2 ^ (Nat.log2 a - Nat.log2 b) := by gcongr
          _ = 2 * 2 ^ Nat.log2 a := by
              rw [pow_succ', mul_assoc, ← pow_add, Nat.add_sub_cancel' hnb]
          _ ≤ 2 * a := by gcongr
      · calc a < 2 ^ (Nat.log2 a + 1) := ha_hi
          _ = 2 * (2 ^ Nat.log2 b * 2 ^ (Nat.log2 a - Nat.log2 b)) := by
              rw [← pow_add, Nat.add_sub_cancel' hnb, pow_succ']
          _ ≤ 2 * (b * 2 ^ (Nat.log2 a - Nat.log2 b)) := by gcongr
  have hba2 : b1 ≤ a2 := by
    dsimp only [a2]; split_ifs with h <;> omega
  have ha2b : a2 < 2 * b1 := by
    dsimp only [a2]; split_ifs with h <;> omega
  have hlog_split : Real.log ((a : ℝ) / (b : ℝ)) =
      Real.log ((a2 : ℝ) / (b1 : ℝ)) + (k : ℝ) * Real.log 2 := by
    have hbR : (b : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ).mpr hb).ne'
    have hpow_rel : ((a : ℝ) / (b : ℝ)) = ((a2 : ℝ) / (b1 : ℝ)) * (2 : ℝ) ^ k := by
      have h1 := zpow_two_rel a b k0 hbR
      have h2 := zpow_two_step a1 b1 k0
      exact (h2.trans h1).symm
    rw [hpow_rel, Real.log_mul (by positivity) (by positivity), Real.log_zpow]
  have hj_lo : 128 ≤ j := by
    dsimp only [j]
    exact (Nat.le_div_iff_mul_le hb1_pos).mpr (by nlinarith)
  have hj_hi : j < 256 := by
    dsimp only [j]
    exact (Nat.div_lt_iff_lt_mul hb1_pos).mpr (by omega)
  have hj_sub : j - 128 < 129 := by omega
  have hv_pos : 0 < v := Nat.mul_pos (by omega) hb1_pos
  have hv_le : v ≤ a2 * 128 := Nat.div_mul_le_self (a2 * 128) b1
  let t_true : ℝ := ((a2 * 128 - v : ℕ) : ℝ) / (v : ℝ)
  have ht_true_nonneg : 0 ≤ t_true := by positivity
  have hfactor : (a2 : ℝ) / (b1 : ℝ) = ((j : ℝ) / 128) * (1 + t_true) := by
    have hb1R : (b1 : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ).mpr hb1_pos).ne'
    have hjR : (j : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ).mpr (by omega : 0 < j)).ne'
    have hvR : (v : ℝ) = (j : ℝ) * (b1 : ℝ) := by dsimp only [v]; push_cast; rfl
    have hsub : ((a2 * 128 - v : ℕ) : ℝ) = (a2 : ℝ) * 128 - (v : ℝ) := by
      rw [Nat.cast_sub hv_le]; push_cast; rfl
    simp only [t_true, hsub, hvR]
    field_simp [hb1R, hjR]; ring
  have hlog_a2 : Real.log ((a2 : ℝ) / (b1 : ℝ)) =
      Real.log ((j : ℝ) / 128) + Real.log (1 + t_true) := by
    rw [hfactor, Real.log_mul (by positivity) (by linarith)]
  have hA : (logTab (j - 128) : ℝ) / (UNIT : ℝ) ≤ Real.log ((j : ℝ) / 128) := by
    have h1 : (logTab (j - 128) : ℝ) ≤ (reducedLogLo (128 + (j - 128)) 128 : ℝ) :=
      Nat.cast_le.mpr (log_tab_le_reducedLogLo hj_sub)
    have hj_eq : 128 + (j - 128) = j := by omega
    rw [hj_eq] at h1
    have h2 := reducedLogLo_le_log (a := j) (b := 128) (by norm_num) hj_lo
    have hU : (0 : ℝ) < (UNIT : ℝ) := by norm_num [UNIT]
    calc (logTab (j - 128) : ℝ) / (UNIT : ℝ)
        ≤ (reducedLogLo j 128 : ℝ) / (UNIT : ℝ) := div_le_div_of_nonneg_right h1 hU.le
      _ ≤ Real.log ((j : ℝ) / 128) := by simpa using h2
  have hB : (kterm : ℝ) / (UNIT : ℝ) ≤ (k : ℝ) * Real.log 2 := by
    dsimp only [kterm]
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
      rw [mul_div_assoc]
      have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact mul_le_mul_of_nonneg_left LOG2_LO_le_log_two hkR
    · simp only [hk, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
      rw [mul_div_assoc]
      have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hk
      exact mul_le_mul_of_nonpos_left log_two_le_LOG2_HI hkR
  have hC : ((t : ℝ) - (t2 : ℝ)) / (UNIT : ℝ) ≤ Real.log (1 + t_true) := by
    have hU : (0 : ℝ) < (UNIT : ℝ) := by norm_num [UNIT]
    have ht_le : (t : ℝ) / (UNIT : ℝ) ≤ t_true := by
      dsimp only [t, t_true]
      have h1 := nat_div_le_real_div ((a2 * 128 - v) * UNIT) v
      push_cast at h1
      rw [div_le_iff₀ hU]
      calc (((a2 * 128 - v) * UNIT / v : ℕ) : ℝ)
          ≤ ((a2 * 128 - v : ℕ) : ℝ) * (UNIT : ℝ) / (v : ℝ) := h1
        _ = ((a2 * 128 - v : ℕ) : ℝ) / (v : ℝ) * (UNIT : ℝ) := by ring
    have ht2_ge : ((t : ℝ) / (UNIT : ℝ)) ^ 2 / 2 ≤ (t2 : ℝ) / (UNIT : ℝ) :=
      sq_div_two_le_ceil t UNIT (by norm_num [UNIT])
    have hlog_mono : Real.log (1 + (t : ℝ) / (UNIT : ℝ)) ≤ Real.log (1 + t_true) :=
      Real.log_le_log (by positivity) (by linarith)
    have hquad := log_one_add_ge_sub_sq (t := (t : ℝ) / (UNIT : ℝ)) (by positivity)
    rw [sub_div]
    linarith
  rw [hlog_split, hlog_a2]
  have hgoal := combine_quicklog (logTab (j - 128)) kterm t t2 UNIT
      (Real.log ((j : ℝ) / 128)) ((k : ℝ) * Real.log 2) (Real.log (1 + t_true)) hA hB hC
  linarith

def hbLo (x n : ℕ) : ℤ :=
  if x = 0 ∨ x = n then 0
  else (x : ℤ) * quicklogLo n x + ((n - x : ℕ) : ℤ) * quicklogLo n (n - x)

def hbHi (x n : ℕ) : ℤ :=
  if x = 0 ∨ x = n then 0
  else -((x : ℤ) * quicklogLo x n) - ((n - x : ℕ) : ℤ) * quicklogLo (n - x) n

lemma hbLo_le_binEnt {x n : ℕ} (hn : 0 < n) (hx : x ≤ n) :
    ((hbLo x n : ℤ) : ℝ) / ((n * UNIT : ℕ) : ℝ) ≤ binEnt ((x : ℝ) / (n : ℝ)) := by
  unfold hbLo
  split_ifs with h
  · rcases h with rfl | rfl
    · simp [binEnt_zero]
    · have hxR : (x : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ).mpr hn).ne'
      simp [div_self hxR, binEnt_one]
  · push Not at h
    have hx_pos : 0 < x := Nat.pos_of_ne_zero h.1
    have hnx_pos : 0 < n - x := by omega
    have h1 := quicklogLo_le_log hn hx_pos
    have h2 := quicklogLo_le_log hn hnx_pos
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos (α := ℝ).mpr hn
    have hnx : ((n - x : ℕ) : ℝ) / (n : ℝ) = 1 - (x : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hx, sub_div, div_self hnR.ne']
    have h1mx : (0 : ℝ) ≤ 1 - (x : ℝ) / (n : ℝ) := by rw [← hnx]; positivity
    have hlog1 : Real.log ((n : ℝ) / (x : ℝ)) = -Real.log ((x : ℝ) / (n : ℝ)) := by
      rw [← Real.log_inv, inv_div]
    have hlog2 : Real.log ((n : ℝ) / ((n - x : ℕ) : ℝ)) = -Real.log (1 - (x : ℝ) / (n : ℝ)) := by
      rw [← hnx, ← Real.log_inv, inv_div]
    rw [hlog1] at h1; rw [hlog2] at h2
    rw [binEnt_eq]
    have hmul1 : ((x : ℝ) / (n : ℝ)) * ((quicklogLo n x : ℝ) / (UNIT : ℝ)) ≤
        -((x : ℝ) / (n : ℝ)) * Real.log ((x : ℝ) / (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (x : ℝ) / (n : ℝ))
      linarith
    have hmul2 : (1 - (x : ℝ) / (n : ℝ)) * ((quicklogLo n (n - x) : ℝ) / (UNIT : ℝ)) ≤
        -(1 - (x : ℝ) / (n : ℝ)) * Real.log (1 - (x : ℝ) / (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h2 h1mx
      linarith
    push_cast
    have hrew : ((x : ℝ) * (quicklogLo n x : ℝ) + ((n - x : ℕ) : ℝ) * (quicklogLo n (n - x) : ℝ)) /
        ((n : ℝ) * (UNIT : ℝ)) =
        ((x : ℝ) / (n : ℝ)) * ((quicklogLo n x : ℝ) / (UNIT : ℝ)) +
        (1 - (x : ℝ) / (n : ℝ)) * ((quicklogLo n (n - x) : ℝ) / (UNIT : ℝ)) := by
      rw [← hnx]; ring
    rw [hrew]
    linarith

lemma binEnt_le_hbHi {x n : ℕ} (hn : 0 < n) (hx : x ≤ n) :
    binEnt ((x : ℝ) / (n : ℝ)) ≤ ((hbHi x n : ℤ) : ℝ) / ((n * UNIT : ℕ) : ℝ) := by
  unfold hbHi
  split_ifs with h
  · rcases h with rfl | rfl
    · simp [binEnt_zero]
    · have hxR : (x : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ).mpr hn).ne'
      simp [div_self hxR, binEnt_one]
  · push Not at h
    have hx_pos : 0 < x := Nat.pos_of_ne_zero h.1
    have hnx_pos : 0 < n - x := by omega
    have h1 := quicklogLo_le_log hx_pos hn
    have h2 := quicklogLo_le_log hnx_pos hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos (α := ℝ).mpr hn
    have hnx : ((n - x : ℕ) : ℝ) / (n : ℝ) = 1 - (x : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hx, sub_div, div_self hnR.ne']
    have h1mx : (0 : ℝ) ≤ 1 - (x : ℝ) / (n : ℝ) := by rw [← hnx]; positivity
    rw [hnx] at h2
    rw [binEnt_eq]
    have hmul1 : -((x : ℝ) / (n : ℝ)) * Real.log ((x : ℝ) / (n : ℝ)) ≤
        -((x : ℝ) / (n : ℝ)) * ((quicklogLo x n : ℝ) / (UNIT : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (x : ℝ) / (n : ℝ))
      linarith
    have hmul2 : -(1 - (x : ℝ) / (n : ℝ)) * Real.log (1 - (x : ℝ) / (n : ℝ)) ≤
        -(1 - (x : ℝ) / (n : ℝ)) * ((quicklogLo (n - x) n : ℝ) / (UNIT : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h2 h1mx
      linarith
    push_cast
    have hrew : (-((x : ℝ) * (quicklogLo x n : ℝ)) - ((n - x : ℕ) : ℝ) * (quicklogLo (n - x) n : ℝ)) /
        ((n : ℝ) * (UNIT : ℝ)) =
        -((x : ℝ) / (n : ℝ)) * ((quicklogLo x n : ℝ) / (UNIT : ℝ)) -
        (1 - (x : ℝ) / (n : ℝ)) * ((quicklogLo (n - x) n : ℝ) / (UNIT : ℝ)) := by
      rw [← hnx]; ring
    rw [hrew]
    linarith

end FranklUnionClosedEntropy
