import LogRankSignedRectangleAndTensorSystems.LrsBase
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

-- Song–Zhang, Lemma 3.10. A maximizing scale is not terminal.
theorem overlapScale (r : ℕ → ℝ) {d : ℝ} {L : ℕ}
    (h₀ : 1 / 2 < r 0) (he : r L ≤ d) (hL : 4 * d ≤ 2 ^ L) :
    ∃ j < L, (∀ i ≤ L, r i / 2 ^ i ≤ r j / 2 ^ j) ∧
      1 / 2 < r j / 2 ^ j ∧ r (j + 1) ≤ 2 * r j := by
  have hne : (Finset.range (L+1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image _ (fun i => r i / 2 ^ i) hne
  have hr : 1 / 2 < r j / 2 ^ j := by
    have h := hm 0 (Finset.mem_range.mpr (by omega))
    rw [pow_zero, div_one] at h
    exact h₀.trans_le h
  have hj' := Finset.mem_range.mp hj
  have hs : j < L := by
    by_contra h
    have hjL : j = L := by omega
    rw [hjL, lt_div_iff₀ (by positivity)] at hr
    linarith only [hr, he, hL, show 0 < (2 : ℝ) ^ L by positivity]
  refine ⟨j, hs, fun i hi => hm i (Finset.mem_range.mpr (by omega)), hr, ?_⟩
  have hn := hm (j+1) (Finset.mem_range.mpr (by omega))
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ] at hn
  apply le_of_mul_le_mul_right _ (show 0 < (2 : ℝ) ^ j by positivity)
  linarith only [hn]

-- Squared inequalities for (26) and (34) yield the strict constants needed
-- in (35) without decimal approximations.
theorem overlapTransportCost {r a b : ℝ} (hr : 0 ≤ r)
    (ha : 64 * a ^ 2 ≤ 6 * r ^ 2) (hb : 32 * b ^ 2 ≤ 33 * r ^ 2) :
    a + b ≤ (4 / 3) * r := by
  have hu : |a| ≤ 5 / 16 * r := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    linarith only [ha, sq_nonneg r]
  have hv : |b| ≤ 49 / 48 * r := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    linarith only [hb, sq_nonneg r]
  linarith only [(abs_le.mp hu).2, (abs_le.mp hv).2]

-- Here s² is the selected rank mass, p² the same-scale overlap and t² the
-- adjacent-scale overlap. These are the scalar implications of (37)–(39).
theorem adjacentOverlap {s p t a b : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p)
    (ha : 64 * a ^ 2 ≤ 6 * (s ^ 2) ^ 2) (hb : 32 * b ^ 2 ≤ 33 * (s ^ 2) ^ 2)
    (he : s ^ 2 - p ^ 2 ≤ (a + b) / 2) (hc : p ≤ t + s / 8) :
    s ^ 2 / 5 ≤ t ^ 2 := by
  have h := overlapTransportCost (sq_nonneg s) ha hb
  have hp' : 23 / 40 * s ≤ p := by
    apply (sq_le_sq₀ (by positivity) hp).mp
    linarith only [h, he, sq_nonneg s]
  have ht : 9 / 20 * s ≤ t := by linarith only [hp', hc]
  linarith only [pow_le_pow_left₀ (by positivity) ht 2, sq_nonneg s]

-- Summing the geometric cost of subthreshold singular values in (25).
theorem spectralTailSeries (m : ℕ) :
    (∑ h ∈ Finset.range m, (4 : ℝ) * (1 / 32) ^ h) ≤ 128 / 31 := by
  have e : (∑ h ∈ Finset.range m, (4 : ℝ) * (1 / 32) ^ h) =
      128 / 31 * (1 - (1 / 32) ^ m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [e]
  linarith only [show 0 ≤ ((1 : ℝ) / 32) ^ m by positivity]


-- For a common coupling the expected rank is summed over scales. A shift
-- loses only the initial mass, with the added tail paid from that mass.
theorem shiftedWeight (w : ℕ → ℝ) (L h : ℕ) (hp : ∀ i, 0 ≤ w i)
    (ht : ∀ m, (∑ i ∈ Finset.range m, w (L+i)) ≤ w 0) :
    (∑ j ∈ Finset.range L, w (j+h)) ≤ ∑ j ∈ Finset.range L, w j := by
  cases h with
  | zero => simp
  | succ h =>
    have e : (∑ i ∈ Finset.range (h+1), w i) + (∑ j ∈ Finset.range L, w (j+(h+1))) =
        (∑ j ∈ Finset.range L, w j) + (∑ i ∈ Finset.range (h+1), w (L+i)) := by
      rw [← Finset.sum_range_add, Nat.add_comm L, Finset.sum_range_add w (h+1) L]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => congrArg w (Nat.add_comm _ _))
    have ha := Finset.single_le_sum (s := Finset.range (h+1)) (f := w)
      (fun j _ => hp j) (Finset.mem_range.mpr (Nat.succ_pos h))
    linarith only [e,ha,ht (h+1)]

theorem endWeight (w : ℕ → ℝ) (L : ℕ)
    (hd : ∀ i, w (L+i) ≤ w 0 / 2 * (1/2)^i) (hp : 0 ≤ w 0) (m : ℕ) :
    (∑ i ∈ Finset.range m, w (L+i)) ≤ w 0 := by
  have e : (∑ i ∈ Finset.range m, w 0 / 2 * (1/2)^i) = w 0 * (1 - (1/2)^m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,ih,pow_succ]
      ring
  apply (Finset.sum_le_sum (fun i _ => hd i)).trans
  rw [e]
  exact mul_le_of_le_one_right hp (sub_le_self _ (by positivity))

theorem simultaneousTail (w : ℕ → ℝ) (L m : ℕ) (hp : ∀ i, 0 ≤ w i)
    (hd : ∀ i, w (L+i) ≤ w 0 / 2 * (1/2)^i) :
    (∑ j ∈ Finset.range L, ∑ h ∈ Finset.range m, 4 * (1/32)^h * w (j+(h+2))) ≤
      128/31 * ∑ j ∈ Finset.range L, w j := by
  rw [Finset.sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (spectralTailSeries m)
    (Finset.sum_nonneg (fun j _ => hp j)))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro h _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (shiftedWeight w L (h+2) hp (endWeight w L hd (hp 0)))
    (by positivity)

theorem commonCoupling {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : 1/b - 1/a = 1/c) : a*b = c*(a-b) := by
  field_simp at h
  linarith only [h]

end LogRankSignedRectangleAndTensorSystems
