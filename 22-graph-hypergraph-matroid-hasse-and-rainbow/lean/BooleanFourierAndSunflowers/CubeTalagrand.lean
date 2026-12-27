module
public import BooleanFourierAndSunflowers.CubeInfluence

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Cube
open Finset
variable {n : ℕ}

open Real

/-- The logarithmic factor can be paid for frequency by frequency. -/
theorem log_weight {a : ℝ} (ha : 0 < a) (d : ℕ) (b : ℝ) :
    b^2 / (d:ℝ) * (1 + log (1/a)) ≤
      4*b^2 + (b^2 / 3^d) * (2 / √a) := by
  have hs := Real.sqrt_pos.mpr ha
  have hp : 0 < (3:ℝ)^d := by positivity
  have hu := log_le_sub_one_of_pos (show 0 < ((3:ℝ)^d * √a)⁻¹ by positivity)
  rw [log_inv, log_mul hp.ne' hs.ne', log_pow, log_sqrt ha.le] at hu
  have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3))
    (Nat.cast_nonneg (α := ℝ) d)
  have hx : 1 + log (1/a) ≤ 4*(d:ℝ) + 2 * ((3:ℝ)^d * √a)⁻¹ := by
    rw [one_div, log_inv]
    linarith only [hl, hu]
  rcases Nat.eq_zero_or_pos d with h|h
  · simp only [h, Nat.cast_zero, div_zero, zero_mul]
    positivity
  have hd : (1:ℝ) ≤ d := by exact_mod_cast h
  have hd' : (0:ℝ) < d := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left hx (by positivity)) ?_
  rw [mul_add]
  have e : b^2 / (d:ℝ) * (4*d) = 4*b^2 := by field_simp
  rw [e]
  apply add_le_add_right
  calc
    _ ≤ b^2 * (2 * ((3:ℝ)^d * √a)⁻¹) :=
      mul_le_mul_of_nonneg_right (div_le_self (sq_nonneg _) hd) (by positivity)
    _ = _ := by field_simp

theorem share_weight {f : Signal n} (hf : Signed f) (i : Fin n) :
    share f i * (1 + log (1 / inf f i)) ≤ 6 * inf f i := by
  rcases (show 0 ≤ inf f i from mass_nn _).eq_or_lt with he|ha
  · have hs := share_le f i
    rw [← he] at hs ⊢
    simpa using hs
  have hm := Real.sqrt_pos.mpr ha
  unfold share
  rw [sum_mul]
  refine le_trans (sum_le_sum (s := univ) fun t _ =>
    log_weight ha t.card (coef (diff i f) t)) ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← parseval]
  change 4 * inf f i + _ ≤ _
  refine le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (derivative_dual hf i) (by positivity))) ?_
  apply le_of_eq
  field_simp
  ring

theorem log_denom {f : Signal n} (hf : Signed f) (i : Fin n) :
    0 < 1 + log (1 / inf f i) := by
  rcases (show 0 ≤ inf f i from mass_nn _).eq_or_lt with he|ha
  · simp [← he]
  exact add_pos_of_pos_of_nonneg one_pos (log_nonneg ((le_div_iff₀ ha).mpr
    (by simpa using inf_le_one hf i)))

theorem talagrand {f : Signal n} (hf : Signed f) :
    variance f ≤ 6 * ∑ i, inf f i / (1 + log (1 / inf f i)) := by
  rw [variance_share, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (log_denom hf i)).mpr (share_weight hf i)


theorem log_dim {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 < x)
    (h : √x * a ≤ 1) : log x ≤ 2 * (1 + log (1/a)) := by
  have h₁ := log_le_log (sqrt_pos.mpr hx) ((le_div_iff₀ ha).mpr h)
  rw [log_sqrt hx.le] at h₁
  linarith only [h₁]

theorem kkl {f : Signal n} (hf : Signed f) (hn : 2 ≤ n) :
    ∃ i, variance f * log n / (12*n) ≤ inf f i := by
  have hpos : 0 < n := by omega
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hpos
  have hx : (0:ℝ) < n := by positivity
  have hl := log_nonneg hn'
  have hu : variance f ≤ 1 := by
    rw [variance, signed_mass hf]
    exact sub_le_self _ (sq_nonneg _)
  obtain ⟨i, _, hmax⟩ := exists_max_image univ (inf f) (univ_nonempty_iff.mpr
    ⟨⟨0,hpos⟩⟩)
  refine ⟨i, (div_le_iff₀ (by positivity)).mpr ?_⟩
  rcases le_or_gt (√(n:ℝ) * inf f i) 1 with small|large
  · have key (j : Fin n) : share f j * log n ≤ 12 * inf f i := by
      have hm := hmax j (mem_univ j)
      have he : 0 ≤ share f j := sum_nonneg fun _ _ => by positivity
      rcases (show 0 ≤ inf f j from mass_nn _).eq_or_lt with h|h
      · have ez := le_antisymm ((share_le f j).trans h.ge) he
        rw [ez, zero_mul]
        exact mul_nonneg (by norm_num) (h.le.trans hm)
      have hl' := log_dim h hx ((mul_le_mul_of_nonneg_left hm (sqrt_nonneg _)).trans small)
      linarith only [mul_le_mul_of_nonneg_left hl' he, share_weight hf j, hm]
    rw [variance_share, sum_mul]
    refine le_trans (sum_le_sum fun j _ => key j) ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  · have hs := log_le_sub_one_of_pos (sqrt_pos.mpr hx)
    rw [log_sqrt hx.le] at hs
    have h₁ := mul_le_mul_of_nonneg_left large.le (sqrt_nonneg (n:ℝ))
    rw [← mul_assoc, ← sq, sq_sqrt hx.le] at h₁
    have h₂ : 0 ≤ inf f i := mass_nn _
    nlinarith only [hs, h₁, mul_le_mul_of_nonneg_right hu hl, mul_nonneg hx.le h₂]

end BooleanFourierAndSunflowers.Cube
