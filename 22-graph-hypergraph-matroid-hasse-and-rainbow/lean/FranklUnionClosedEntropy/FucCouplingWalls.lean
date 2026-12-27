import FranklUnionClosedEntropy.FucConcavity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 850000

namespace FranklUnionClosedEntropy

noncomputable def critical : ℝ := (3 - Real.sqrt 5) / 2

theorem critical_bounds : 381 / 1000 < critical ∧ critical < 382 / 1000 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h0 := Real.sqrt_nonneg 5
  unfold critical
  constructor <;> nlinarith

theorem critical_eq : (1 - critical) ^ 2 = critical := by
  unfold critical
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem entropy_strict_low {x y : ℝ} (h : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1 / 2) :
    binEnt x < binEnt y := by
  rw [← binEnt_symm x, ← binEnt_symm y]
  exact binEnt_strictAntiOn_half ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ (by linarith)

theorem entropy_closer {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hs : x + y < 1) :
    binEnt x < binEnt y := by
  by_cases hy : y ≤ 1 / 2
  · exact entropy_strict_low hx hxy hy
  rw [← binEnt_symm y]
  exact entropy_strict_low hx (by linarith) (by linarith)

theorem entropy_positive {x : ℝ} (h : 0 < x) (h1 : x < 1) : 0 < binEnt x := by
  simpa only [binEnt_zero] using entropy_closer le_rfl h (by linarith)

theorem independent_power_order {p : ℝ} {k : ℕ} (hp : 0 < p) (hp' : p < 1) (hk : 2 ≤ k) :
    (1 - p) ^ k < 1 - p := by
  calc (1 - p) ^ k ≤ (1 - p) ^ 2 :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hk
    _ < 1 - p := by nlinarith

theorem independent_power_strict {p : ℝ} {k : ℕ} (hp : 0 < p) (hp' : p < 1) (hk : 2 ≤ k) :
    binEnt p < binEnt (1 - (1 - p) ^ k) ↔ p < (1 - p) ^ k := by
  rw [binEnt_symm]
  have h := independent_power_order hp hp' hk
  constructor
  · intro hlt
    by_contra! hle
    rcases hle.eq_or_lt with he | he
    · rw [he] at hlt
      exact lt_irrefl _ hlt
    · exact (entropy_closer (pow_nonneg (by linarith : 0 ≤ 1 - p) k) he
        (by linarith)).not_ge hlt.le
  · exact fun ht => entropy_closer hp.le ht (by linarith)

theorem independent_power_loss {p : ℝ} {k : ℕ} (hp : 0 < p) (hp' : p < 1) (hk : 2 ≤ k) :
    binEnt (1 - (1 - p) ^ k) < binEnt p ↔ (1 - p) ^ k < p := by
  rw [binEnt_symm]
  have h := independent_power_order hp hp' hk
  constructor
  · intro hlt
    by_contra! hle
    rcases hle.eq_or_lt with he | he
    · rw [← he] at hlt
      exact lt_irrefl _ hlt
    · exact (entropy_closer hp.le he (by linarith)).not_ge hlt.le
  · exact fun ht => entropy_closer (pow_nonneg (by linarith : 0 ≤ 1 - p) k) ht (by linarith)

theorem independent_pair_gain {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    binEnt p < binEnt (2 * p - p ^ 2) ↔ p < critical := by
  rw [show 2 * p - p ^ 2 = 1 - (1 - p) ^ 2 by ring, independent_power_strict hp hp' le_rfl]
  have hb := critical_bounds
  have he : (1 - p) ^ 2 - p = (critical - p) * (3 - p - critical) := by
    nlinarith only [critical_eq]
  have hu : 0 < 3 - p - critical := by linarith
  rw [← sub_pos, he, mul_pos_iff_of_pos_right hu, sub_pos]

theorem independent_pair_loss {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    binEnt (2 * p - p ^ 2) < binEnt p ↔ critical < p := by
  rw [show 2 * p - p ^ 2 = 1 - (1 - p) ^ 2 by ring, independent_power_loss hp hp' le_rfl]
  have he : p - (1 - p) ^ 2 = (p - critical) * (3 - p - critical) := by
    nlinarith only [critical_eq]
  have hu : 0 < 3 - p - critical := by linarith [critical_bounds.2]
  rw [← sub_pos, he, mul_pos_iff_of_pos_right hu, sub_pos]

theorem independent_pair_equal :
    binEnt (2 * critical - critical ^ 2) = binEnt critical := by
  rw [show 2 * critical - critical ^ 2 = 1 - critical by nlinarith [critical_eq],
    binEnt_symm]

theorem independent_pair_wall {p c : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hc : 1 / 2 ≤ c) (h : c * (2 * binEnt p) ≤ binEnt (2 * p - p ^ 2)) :
    p ≤ critical := by
  by_contra! hl
  have hloss := (independent_pair_loss hp hp').2 hl
  nlinarith only [h, hloss, mul_nonneg (sub_nonneg.mpr hc) (entropy_positive hp hp').le]

theorem all_independent_powers_fail {p : ℝ} (hp : critical < p) (hp' : p < 1)
    (k : ℕ) (hk : 2 ≤ k) : binEnt (1 - (1 - p) ^ k) < binEnt p := by
  have h0 : 0 < p := by linarith [critical_bounds.1]
  apply (independent_power_loss h0 hp' hk).2
  apply lt_of_le_of_lt (pow_le_pow_of_le_one (by linarith : 0 ≤ 1-p) (by linarith) hk)
  have h := (independent_pair_loss h0 hp').2 hp
  rw [show 2 * p - p ^ 2 = 1 - (1 - p) ^ 2 by ring] at h
  exact (independent_power_loss h0 hp' le_rfl).1 h

theorem shared_bit_gain {x a : ℝ} (hx : 0 < x) (hx' : x < 1)
    (ha : 0 ≤ a) (ha' : a < 1) :
    binEnt x < binEnt (x ^ 2 + a * (x - x ^ 2)) ↔
      1 - x < x ^ 2 + a * (x - x ^ 2) := by
  let r := x ^ 2 + a * (x - x ^ 2)
  have h : 0 < x - x ^ 2 := by nlinarith
  have hr : r < x := by dsimp [r]; nlinarith only [mul_pos (sub_pos.mpr ha') h]
  have hz : 0 ≤ r := add_nonneg (sq_nonneg _) (mul_nonneg ha h.le)
  rw [← binEnt_symm x]
  change binEnt (1 - x) < binEnt r ↔ 1 - x < r
  constructor
  · intro he
    by_contra! hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at he
      exact lt_irrefl _ he
    · exact (entropy_closer hz hlt (by linarith)).not_ge he.le
  · exact fun ht => entropy_closer (by linarith) ht (by linarith)

theorem power_wall_rational :
    (1 - (318 : ℝ) / 1000) ^ 3 < 318 / 1000 ∧
    (1 - (276 : ℝ) / 1000) ^ 4 < 276 / 1000 ∧
    (317 : ℝ) / 1000 < (1 - 317 / 1000) ^ 3 ∧
    (275 : ℝ) / 1000 < (1 - 275 / 1000) ^ 4 := by norm_num

end FranklUnionClosedEntropy
