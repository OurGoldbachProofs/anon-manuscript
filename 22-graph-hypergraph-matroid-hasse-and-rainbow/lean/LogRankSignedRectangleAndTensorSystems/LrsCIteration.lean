import LogRankSignedRectangleAndTensorSystems.LrsBase
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

-- Song–Zhang, Lemma 3.7, indexing the first unrefined error by zero.
theorem predictionStep {E F X k L e T : ℝ} (hk : 0 < k) (hE : 0 ≤ E)
    (hX : k ^ 2 * X ≤ 1) (hT : T ≤ E * X)
    (hF : F ≤ 2 * e + 2 * (4 * L ^ 2 * T)) :
    F ≤ 8 * (L / k) ^ 2 * E + 2 * e := by
  have hb : T ≤ E / k ^ 2 := by
    apply hT.trans
    rw [le_div_iff₀ (pow_pos hk _)]
    linarith only [mul_le_mul_of_nonneg_left hX hE]
  have hu : 2 * e + 2 * (4 * L ^ 2 * (E / k ^ 2)) = 8 * (L / k) ^ 2 * E + 2 * e := by
    rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [← hu]
  linarith only [hF, mul_le_mul_of_nonneg_left hb (sq_nonneg L)]

theorem predictionIteration {q e : ℝ} (h₀ : 0 ≤ q) (h₁ : 3 * q ≤ 1)
    (he : 0 ≤ e) (E : ℕ → ℝ) (hE : E 0 ≤ 1)
    (step : ∀ j, E (j + 1) ≤ q * E j + 2 * e) (t : ℕ) :
    E t ≤ q ^ t + 3 * e := by
  induction t with
  | zero =>
    rw [pow_zero]
    linarith only [he, hE]
  | succ t ih =>
    rw [pow_succ]
    linarith only [step t, mul_le_mul_of_nonneg_left ih h₀, mul_le_mul_of_nonneg_right h₁ he]

theorem songZhangRatio {r k D L : ℝ} (hk : 0 < k)
    (hk₃ : k ^ 3 = 10 ^ 12 * r) (hD : D * k = 10 ^ 8 * r) (hL : L * k = D) :
    8 * (L / k) ^ 2 = 8 / 10 ^ 8 := by
  have e : L / k = 1 / 10000 := by
    apply (div_eq_iff hk.ne').mpr
    apply mul_right_cancel₀ (pow_pos hk 2).ne'
    linarith only [hk₃, hD, congrArg (fun x => x * k) hL]
  rw [e]
  norm_num

theorem predictionPrecision {r k D L e : ℝ} (hk : 0 < k)
    (hk₃ : k ^ 3 = 10 ^ 12 * r) (hD : D * k = 10 ^ 8 * r) (hL : L * k = D)
    (he : 0 ≤ e) (E : ℕ → ℝ) (hE : E 0 ≤ 1)
    (step : ∀ j, E (j + 1) ≤ 8 * (L / k) ^ 2 * E j + 2 * e)
    {t : ℕ} (ht : ((8 : ℝ) / 10 ^ 8) ^ t ≤ e) :
    E t ≤ 4 * e := by
  rw [songZhangRatio hk hk₃ hD hL] at step
  have h := predictionIteration (by norm_num) (by norm_num) he E hE step t
  linarith only [h, ht]

theorem informationSum {I : ℕ → ℝ} {C k l : ℝ} (hI : I 0 = 0)
    (hi : ∀ j, I (j + 1) - I j ≤ 2 * C * k * l ^ 2) (t : ℕ) :
    I t ≤ 2 * C * k * l ^ 2 * t := by
  induction t with
  | zero => simp [hI]
  | succ t ih =>
    rw [Nat.cast_succ]
    linarith only [ih, hi t]

theorem predictionThreshold {k D L r : ℝ} (hk : 0 < k)
    (hd : D * k = 10 ^ 8 * r) (hl : L * k = D) :
    8 * (L / k) ^ 2 < 1 ↔ 8 * (10 ^ 8 * r) ^ 2 < k ^ 6 := by
  have ratio : L / k * k ^ 3 = 10 ^ 8 * r := by
    rw [show k ^ 3 = k * (k * k) by ring, ← mul_assoc, div_mul_cancel₀ _ hk.ne',
      ← mul_assoc, hl, hd]
  rw [← mul_lt_mul_iff_left₀ (pow_pos hk 6), one_mul, ← ratio]
  have e : 8 * (L / k) ^ 2 * k ^ 6 = 8 * (L / k * k ^ 3) ^ 2 := by ring
  rw [e]

-- A budget obstruction for this recurrence only. If every allowed step has
-- small k and both scale laws hold exactly, a constant error sequence survives.
theorem predictionBudgetWall {B r : ℝ} (hb : B ^ 6 ≤ 8 * (10 ^ 8 * r) ^ 2)
    (k D L : ℕ → ℝ) (hk : ∀ j, 0 < k j) (hs : ∀ j, k j ≤ B)
    (hd : ∀ j, D j * k j = 10 ^ 8 * r) (hl : ∀ j, L j * k j = D j)
    {e : ℝ} (he : 0 ≤ e) :
    ∃ E : ℕ → ℝ, E 0 = 1 ∧
      (∀ j, E (j + 1) ≤ 8 * (L j / k j) ^ 2 * E j + 2 * e) ∧ ∀ j, E j = 1 := by
  refine ⟨fun _ => 1, rfl, ?_, fun _ => rfl⟩
  intro j
  have hc := (pow_le_pow_left₀ (hk j).le (hs j) 6).trans hb
  have hw := not_lt.mp (mt (predictionThreshold (hk j) (hd j) (hl j)).mp (not_lt.mpr hc))
  linarith only [hw, he]

-- Even with a free channel scale, these two *charges* cannot both
-- be small. They are upper-bound accounting terms, not measured costs.
theorem freeChannelBudget {k L r H B : ℝ} (hk : 0 < k) (hl : 0 < L)
    (hr : 0 < r) (hh : 0 < H) (hc : 8 * (L / k) ^ 2 < 1)
    (hkB : k * H ^ 6 ≤ B) (hi : r * H ^ 4 ≤ B * k * L) :
    8 * (r * H ^ 16) ^ 2 < B ^ 6 := by
  have hb := lt_of_lt_of_le (by positivity : 0 < k * H ^ 6) hkB
  have cap : r * H ^ 16 ≤ B ^ 3 * (L / k) := by
    calc
      _ = r * H ^ 4 * (k * H ^ 6)^2 / k^2 := by field_simp
      _ ≤ B * k * L * B^2 / k^2 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul hi (pow_le_pow_left₀ (by positivity) hkB 2) (by positivity)
            (by positivity)) (by positivity)
      _ = _ := by field_simp
  calc
    _ ≤ 8 * (B ^ 3 * (L / k))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) cap 2) (by norm_num)
    _ = 8 * (L / k)^2 * B^6 := by ring
    _ < B^6 := by simpa using mul_lt_mul_of_pos_right hc (pow_pos hb 6)

theorem retunedChannel {k L r H : ℝ} (hk : 0 < k)
    (hb : k ^ 3 * H ^ 2 = 10 ^ 12 * r) (hl : 10 ^ 4 * L = k) :
    8 * (L / k)^2 = 8 / 10 ^ 8 ∧
    (k * H ^ 6) * k * L = 10 ^ 8 * r * H ^ 4 ∧
    (k * H ^ 6)^3 = 10 ^ 12 * r * H ^ 16 := by
  have he : L = k / 10 ^ 4 := by linarith
  rw [he]
  refine ⟨?_,?_,?_⟩
  · field_simp
  · linarith only [congrArg (fun z => z * H ^ 4) hb]
  · linarith only [congrArg (fun z => z * H ^ 16) hb]

end LogRankSignedRectangleAndTensorSystems
