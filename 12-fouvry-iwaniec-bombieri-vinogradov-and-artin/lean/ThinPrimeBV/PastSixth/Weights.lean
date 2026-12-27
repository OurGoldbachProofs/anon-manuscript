import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ThinPrimeBV.PastSixth.Weights

/-- The exponents may include repeated primes. The penalty is counted with multiplicity. -/
noncomputable def cost (y t : ℝ) : ℝ := max 0 (1 - t/y)

theorem richert {ι : Type} (I : Finset ι) (a : ι → ℝ) {y u threshold : ℝ}
    (hy : 0 < y) (budget : ∑ i ∈ I, a i ≤ u) (cap : threshold ≤ 6-u/y)
    (good : ∑ i ∈ I, cost y (a i) < threshold) : I.card ≤ 5 := by
  have h : ∑ i ∈ I, (1-a i/y) < threshold :=
    (Finset.sum_le_sum (fun i (_ : i ∈ I) => le_max_right (0 : ℝ) (1-a i/y))).trans_lt good
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hn : (I.card : ℝ) < 6 := by
    linarith [div_le_div_of_nonneg_right budget hy.le]
  exact Nat.le_of_lt_succ (by exact_mod_cast hn)

/-- A finite sample with bounded weight, including any prescribed exclusions. -/
theorem from_weight {ι : Type} (I : Finset ι) (ok : ι → Prop) [DecidablePred ok]
    (w : ι → ℝ) (unit : ∀ i ∈ I, w i ≤ 1) (supp : ∀ i ∈ I, 0 < w i → ok i) :
    ∑ i ∈ I, w i ≤ ((I.filter ok).card : ℝ) := by
  have h : ∑ i ∈ I, w i ≤ ∑ i ∈ I, if ok i then (1 : ℝ) else 0 := by
    apply Finset.sum_le_sum
    intro i hi
    split
    · exact unit i hi
    · rename_i hn
      exact le_of_not_gt fun e => hn (supp i hi e)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h

theorem pair_limit (a b c d e : ℝ) (h : a ≤ b) (h₁ : b ≤ c) (h₂ : b ≤ d)
    (h₃ : b ≤ e) (h₄ : a+b+c+d+e ≤ 1) : a+b ≤ 2/5 := by linarith

theorem switch_worst :
    (2:ℚ)/5 < 1/2-2/36 ∧ 1/(1/2-2/36-2/5 : ℚ) = 45/2 := by norm_num

theorem single_cost (t h z y : ℚ) (h₁ : t ≠ 0) (h₂ : h ≠ 0)
    (h₃ : y ≠ 0) (h₄ : t-h*z ≠ 0) :
    (1-(t-h*z)/y)*z/(h*(t-h*z)) =
    z/t*(z/(t-h*z)+(1-t/y)/h) := by
  field_simp
  ring

theorem main_margin {a p : ℝ} (ha : 20211/1000 ≤ a) (hp : p ≤ 48540/1000) :
    2 < a - p/(6-1/(3/10)) := by norm_num; linarith

theorem rough_margin {a p : ℝ} (ha : 10911/1000 ≤ a) (hp : p ≤ 25546/1000) :
    3/20 < a - p/(6-1/(69/250)) := by norm_num; linarith

theorem crossing {t : ℝ} (lo : 1/3 ≤ t) (hi : t < 1/2) :
    2/(3/4-5*t/4) ≤ 1/(1/2-t) := by
  rw [div_le_div_iff₀ (by linarith : 0 < 3/4-5*t/4) (by linarith : 0 < 1/2-t)]
  linarith

theorem factor_share (l e : ℝ) (h : l + (8/5)*e < 5/6) :
    0 < 1 - (1/6 + l + (8/5)*e) := by linarith

theorem factor_level (v : ℝ) (h : v < 91612/100000) :
    3557/10000 < 3/5-4/15*v := by linarith

theorem divisor_gain (m l v : ℝ) (hm : 2231/10000 ≤ m)
    (hl : l ≤ 693148/1000000) (hv : v ≤ 980830/1000000) :
    33351/100000 < 1/3+2*m/2400 ∧
      2*(1/6 + l + 8/5*v - 2*m/2400) < 4858/1000 := by
  constructor <;> linarith

theorem fixed_tuple {M t L : ℝ} (hL : 0 < L) (h : M*t < 2*L) :
    M*t/(2*L) < 1 := by
  rw [div_lt_iff₀ (by positivity : 0 < 2*L)]
  linarith

/-- Any coefficient signs are valid when both moment inequalities are present. -/
theorem dual_obstruction {ι κ : Type} (I : Finset ι) (J : Finset κ)
    (p : ι → ℝ) (v : ι → κ → ℝ) (c l u : κ → ℝ) (m : ℝ)
    (pos : ∀ i ∈ I, 0 ≤ p i) (total : ∑ i ∈ I, p i = 1)
    (rows : ∀ j ∈ J, l j ≤ ∑ i ∈ I, p i * v i j ∧ ∑ i ∈ I, p i * v i j ≤ u j)
    (bad : ∀ i ∈ I, m + ∑ j ∈ J, c j * v i j ≤ 0) :
    m + ∑ j ∈ J, min (c j * l j) (c j * u j) ≤ 0 := by
  have h : ∑ j ∈ J, min (c j * l j) (c j * u j) ≤
      ∑ j ∈ J, c j * ∑ i ∈ I, p i * v i j := by
    apply Finset.sum_le_sum
    intro j hj
    rcases le_total 0 (c j) with h | h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (rows j hj).1 h)
    exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (rows j hj).2 h)
  apply le_trans (add_le_add_right h m)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => lhs; rw [← one_mul m, ← total, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_nonpos
  intro i hi
  apply le_trans _ (mul_nonpos_of_nonneg_of_nonpos (pos i hi) (bad i hi))
  rw [mul_add, Finset.mul_sum]
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

end ThinPrimeBV.PastSixth.Weights
