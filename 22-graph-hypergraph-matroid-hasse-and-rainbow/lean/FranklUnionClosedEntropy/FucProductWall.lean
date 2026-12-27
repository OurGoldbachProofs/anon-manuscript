import FranklUnionClosedEntropy.FucCouplingWalls

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 850000

namespace FranklUnionClosedEntropy

theorem binEnt_max (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    binEnt x ≤ Real.log 2 := by
  have hhalf : binEnt (1/2) = Real.log 2 := by
    rw [binEnt_eq, show (1 : ℝ) - 1/2 = 1/2 by norm_num, one_div, Real.log_inv]
    ring
  rw [← hhalf]
  rcases lt_or_ge x (1 / 2) with h|h
  · exact (entropy_strict_low hx h le_rfl).le
  · exact binEnt_antitoneOn_half ⟨le_rfl, by norm_num⟩ ⟨h, hx'⟩ h

theorem penalty_identity (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    2 * q * binEnt q - binEnt (q * q) =
    (1 - q) ^ 2 * Real.log (1 - q) + (1 - q ^ 2) * Real.log (1 + q) := by
  have h : 1 - q * q = (1 - q) * (1 + q) := by ring
  rw [binEnt_eq, binEnt_eq, Real.log_mul h0.ne' h0.ne', h,
    Real.log_mul (by linarith : 1 - q ≠ 0) (by linarith : 1 + q ≠ 0)]
  ring

theorem endpoint_diagonal_limit (A B : ℝ) (K : ℝ → ℝ → ℝ)
    (hb : 0 ≤ B)
    (hedge : ∀ x ∈ Set.Icc (0 : ℝ) 1, K x 1 ≤ 0)
    (hdiag : ∀ x ∈ Set.Icc (0 : ℝ) 1, K x x ≤ Real.log 2)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      x * binEnt y + y * binEnt x ≤ 2 * (A * binEnt (x * y) + B * K x y))
    {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    (1 - q) ^ 2 * Real.log (1 - q) + (1 - q ^ 2) * Real.log (1 + q)
      ≤ (2 * (A + B) - 1) * Real.log 2 := by
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.le,h1.le⟩
  have he := h q hq 1 ⟨zero_le_one,le_rfl⟩
  rw [mul_one, binEnt_one] at he
  have ha : 0 ≤ 2 * A - 1 := by
    by_contra! hn
    linarith only [he, mul_nonpos_of_nonneg_of_nonpos hb (hedge q hq),
      mul_neg_of_neg_of_pos hn (entropy_positive h0 h1)]
  have hmax := binEnt_max (q*q) (by positivity) (by nlinarith)
  rw [← penalty_identity q h0 h1]
  linarith only [h q hq q hq, mul_le_mul_of_nonneg_left hmax ha,
    mul_le_mul_of_nonneg_left (hdiag q hq) hb]

lemma log_upper_two :
    Real.log 2 ≤ (693147180561 : ℝ) / 1000000000000 := by
  have h := log_div_le_series6_rem (x := 1/11) (by norm_num) (by norm_num)
  have g := log_div_le_series6_rem (x := 1/9) (by norm_num) (by norm_num)
  have k := log_div_le_series6_rem (x := 1/7) (by norm_num) (by norm_num)
  rw [show (2:ℝ) = (1 + 1/11)/(1 - 1/11) * ((1 + 1/9)/(1 - 1/9)) * ((1 + 1/7)/(1 - 1/7)) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  linarith only [h,g,k]

lemma log_lower_small :
    -(1174116311774 : ℝ) / 1000000000000 ≤ Real.log (1 - 172727 / 250000) := by
  have h := log_div_le_series6_rem (x := 1/11) (by norm_num) (by norm_num)
  have g := log_div_le_series6_rem (x := 1/9) (by norm_num) (by norm_num)
  have k := log_div_ge_series6 (x := 86371/4086371) (by norm_num) (by norm_num)
  rw [show (1:ℝ) - 172727/250000 = ((1 + 86371/4086371)/(1 - 86371/4086371)) /
      ((1 + 1/11)/(1 - 1/11) * ((1 + 1/9)/(1 - 1/9))) ^ 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_mul (by norm_num) (by norm_num)]
  push_cast
  linarith only [h,g,k]

lemma log_lower_large :
    (525265662757 : ℝ) / 1000000000000 ≤ Real.log (1 + 172727 / 250000) := by
  have h := log_div_ge_series6 (x := 1/7) (by norm_num) (by norm_num)
  have g := log_div_ge_series6 (x := 268181/2268181) (by norm_num) (by norm_num)
  rw [show (1:ℝ) + 172727/250000 =
      ((1 + 1/7)/(1 - 1/7)) * ((1 + 268181/2268181)/(1 - 268181/2268181)) by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]
  linarith only [h,g]

theorem product_wall (A B : ℝ) (ψ : ℝ → ℝ) (hb : 0 ≤ B)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) 1, ψ x * ψ x ≤ Real.log 2)
    (hz : ψ 1 * ψ 1 ≤ 0)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      x * binEnt y + y * binEnt x ≤ 2 * (A * binEnt (x * y) + B * (ψ x * ψ y))) :
    1 - (A + B) < (38288526 : ℝ) / 100000000 := by
  have hzero : ψ 1 = 0 := by nlinarith [sq_nonneg (ψ 1)]
  have hdg := endpoint_diagonal_limit A B (fun x y => ψ x * ψ y) hb
    (fun x _ => by simp [hzero]) hd h (q := 172727/250000) (by norm_num) (by norm_num)
  by_contra! he
  have hf : 2 * (A + B) - 1 ≤ (23422948 : ℝ) / 100000000 := by linarith
  have hlog := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hup := mul_le_mul_of_nonneg_right hf hlog.le
  linarith only [hdg,hup,log_lower_small,log_lower_large,log_upper_two]

end FranklUnionClosedEntropy
