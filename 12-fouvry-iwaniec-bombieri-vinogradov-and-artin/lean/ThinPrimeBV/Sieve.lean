import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ThinPrimeBV.Sieve

/-- The support implication for the shifted weighted sieve, in units of log X. -/
theorem weight_support {ι : Type} (S : Finset ι) (t : ι → ℚ) (y l : ℚ)
    (hy : 0 < y) (budget : ∑ i ∈ S, t i ≤ 1) (hl : l ≤ 6-1/y)
    (positive : ∑ i ∈ S, max 0 (1-t i/y) < l) : S.card ≤ 5 := by
  have h : ∑ i ∈ S, (1-t i/y) < l :=
    (Finset.sum_le_sum (fun i (_ : i ∈ S) => le_max_right (0 : ℚ) (1-t i/y))).trans_lt positive
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have b := div_le_div_of_nonneg_right budget hy.le
  have : (S.card : ℚ) < 6 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast this)

/-- A lower certificate for every penalty with the same density envelope. -/
theorem dual_bound {ι : Type} (S : Finset ι) (d k : ι → ℚ) (x : ℚ)
    (hx : 0 ≤ x) (h : ∑ i ∈ S, d i ≤ 1)
    (support : ∀ i ∈ S, k i - x*d i ≤ max 0 (k i - x*d i)) :
    ∑ i ∈ S, k i ≤ x + ∑ i ∈ S, max 0 (k i-x*d i) := by
  have h₁ := Finset.sum_le_sum support
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h₁
  linarith [mul_le_mul_of_nonneg_left h hx]

theorem penalty_dual {ι : Type} (S : Finset ι) (d k : ι → ℚ) (x : ℚ)
    (hx : 0 ≤ x) (h : ∑ i ∈ S, d i ≤ 1) :
    ∑ i ∈ S, k i ≤ x + ∑ i ∈ S, max 0 (k i-x*d i) :=
  dual_bound S d k x hx h (fun _ _ => le_max_right _ _)

theorem selberg_extension (x : ℚ) (h : x ≤ 0) (w : ℚ) (hw : 0 ≤ w) :
    w*x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw h

theorem switched_odds (a b : ℚ) (ha : a ≠ 1) (hb : b ≠ 1) :
    (a+(1-a)*b)/(1-(a+(1-a)*b)) = a/(1-a)+b/(1-b)/(1-a) := by
  rw [show 1-(a+(1-a)*b)=(1-a)*(1-b) by ring]
  have h₁ : 1-a ≠ 0 := sub_ne_zero.mpr ha.symm
  have h₂ : 1-b ≠ 0 := sub_ne_zero.mpr hb.symm
  field_simp
  ring

theorem weight_change (s h t y : ℚ) (hh : h ≠ 0) (hy : y ≠ 0)
    (hs : s-h ≠ 0) :
    (s/h)*(1-(s-h)*t/y)/(s-h) = 1/(s-h)+(1-s*t/y)/h := by
  field_simp
  ring

theorem switched_fraction (b y t : ℚ) (hb : b ≠ 0) (hy : y ≠ 0)
    (ht : t ≠ 0) (hd : b-t ≠ 0) :
    (1-t/y)/(t*(b-t)) = (1/b)/t+(1/b-1/y)/(b-t) := by
  field_simp
  ring

theorem sieve_margin (j R : ℚ) (hj : 168/100 ≤ j) (hr : R ≤ 579/100) :
    R < 6 ∧ 3/2 < 12*j*(6-R)/(6-100/31) := by
  constructor
  · linarith
  · rw [lt_div_iff₀ (by norm_num : 0 < (6:ℚ)-100/31)]
    nlinarith only [hj,hr,mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hr)]

theorem divisor_interval (logTwenty : ℚ) (h : logTwenty < 299574/100000) :
    2*(1/6+logTwenty+32/31) < 839/100 := by linarith

theorem divisor_integral :
    16*((2:ℚ)-1/(1-29/60)) = 32/31 ∧
    (1/2-1/6 : ℚ)/(1/2-29/60) = 20 := by norm_num

theorem prime_factor_threshold (e : ℚ) (h : e < 43461/100000) :
    35513/100000 < 1/2-e/3 := by linarith

theorem richert_parameters :
    (1/36 : ℚ) < 137/1000 ∧ (137/1000 : ℚ) < 1/6 ∧
    (1/6 : ℚ) < 31/100 ∧ (31/100 : ℚ) < 1/2-2*(1/36) ∧
    (1/6 : ℚ)/(1/36) = 6 := by norm_num

end ThinPrimeBV.Sieve
