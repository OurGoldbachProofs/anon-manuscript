import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace PowerSumCert

/-- A global inequality, valid even when the ratio of the two weights
is very far from one. -/
theorem fourth_separation {a c x y : ℝ}
    (ha : 0 < a) (hc : 0 ≤ c) (hx : 0 < x) (hy : 0 < y) (hab : 3 ≤ a * (a * c ^ 4)) :
    5 * x * y ^ 2 ≤ a * (x + c * y) * (x ^ 2 + (c * y) ^ 2) := by
  have hr : (5 : ℝ) / 3 ≤ a * c ^ 2 := by
    have he : (a * c ^ 2) ^ 2 = a * (a * c ^ 4) := by ring
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [he]
    linarith only [hab]
  have h₁ : 0 ≤ a * x ^ 3 := by positivity
  have h₂ : 0 ≤ a * (c * y) * (x - c * y) ^ 2 := by positivity
  have h₃ := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 3 * x * y ^ 2)
  linarith only [h₁, h₂, h₃]

theorem close_fourths {a b c x y : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hx : 0 < x) (hy : 0 < y) (hab : 3 ≤ a * b) (hb : b = a * c ^ 4)
    (hd : |a * x ^ 4 - b * y ^ 4| ≤ 2 * x * y) :
    |c - x / y| ≤ 2 / (5 * y ^ 2) := by
  subst b
  have he := fourth_separation ha hc hx hy hab
  have hf : a * x ^ 4 - a * c ^ 4 * y ^ 4 =
      (c * y - x) * -(a * (x + c * y) * (x ^ 2 + (c * y) ^ 2)) := by ring
  rw [hf, abs_mul, abs_neg, abs_of_nonneg (by positivity :
    0 ≤ a * (x + c * y) * (x ^ 2 + (c * y) ^ 2))] at hd
  have h := (mul_le_mul_of_nonneg_left he (abs_nonneg (c * y - x))).trans hd
  rw [← mul_div_cancel_right₀ c hy.ne', ← sub_div, abs_div, abs_of_pos hy]
  apply (div_le_div_iff₀ hy (by positivity)).mpr
  apply (mul_le_mul_iff_right₀ hx).mp
  linarith only [h]

theorem root_precision {a b c T u : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hT : 0 < T) (hu : 0 ≤ u) (hb : b = a * c ^ 4)
    (hf : a * u ^ 4 ≤ b * T ^ 4) (hg : b * T ^ 4 < a * (u + 1) ^ 4) :
    |u / T - c| < 1 / T := by
  subst b
  rw [mul_assoc, ← mul_pow] at hf hg
  have h₁ := le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (mul_nonneg hc hT.le)
    ((mul_le_mul_iff_right₀ ha).mp hf)
  have h₂ := lt_of_pow_lt_pow_left₀ 4 (by positivity : 0 ≤ u + 1)
    ((mul_lt_mul_iff_right₀ ha).mp hg)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hT).mpr h₁)),
    sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hT]
  linarith only [h₂]

/-- Using the floor of the scaled fourth root, rather than the exact real
fourth root, still yields Legendre's strict approximation criterion. -/
theorem small_gap {a b x y T u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) (hab : 3 ≤ a * b)
    (hd : |a * x ^ 4 - b * y ^ 4| ≤ 2 * x * y)
    (hT : 256 * y ^ 2 ≤ T) (hu : 0 ≤ u)
    (hf : a * u ^ 4 ≤ b * T ^ 4) (hg : b * T ^ 4 < a * (u + 1) ^ 4) :
    |u / T - x / y| < 1 / (2 * y ^ 2) := by
  let c := Real.sqrt (Real.sqrt (b / a))
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc' : b = a * c ^ 4 := by
    unfold c
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity), mul_div_cancel₀ _ ha.ne']
  have hT' : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hp := root_precision ha hc hT' hu hc' hf hg
  have hq := close_fourths ha hc hx hy hab hc' hd
  have h := abs_sub_le (u / T) c (x / y)
  have h' := one_div_le_one_div_of_le (by positivity : 0 < 256 * y ^ 2) hT
  apply (h.trans_lt (add_lt_add_of_lt_of_le (hp.trans_le h') hq)).trans
  field_simp
  norm_num

theorem positive_sum {a b x y : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hab : 3 ≤ a * b) :
    2 * x * y < a * x ^ 4 + b * y ^ 4 := by
  have hq : 2 * x * y ≤ x ^ 4 + y ^ 4 := by
    have h₁ := pow_le_pow_right₀ hx (by decide : 2 ≤ 4)
    have h₂ := pow_le_pow_right₀ hy (by decide : 2 ≤ 4)
    nlinarith only [h₁, h₂, sq_nonneg (x - y)]
  rcases ha.eq_or_lt with he | he
  · rw [← he, one_mul] at hab ⊢
    exact hq.trans_lt (add_lt_add_right (by
      simpa using mul_lt_mul_of_pos_right (show 1 < b by linarith) (by positivity : 0 < y ^ 4)) _)
  · have h₁ := mul_lt_mul_of_pos_right he (by positivity : 0 < x ^ 4)
    have h₂ := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ y ^ 4)
    linarith only [hq, h₁, h₂]


/-- Include the reduced numerator and denominator in the conclusion. -/
theorem fraction_found {ξ : ℝ} {x : ℤ} {y : ℕ} (hy : 0 < y) (hxy : IsCoprime x (y : ℤ))
    (h : |ξ - x / (y : ℝ)| < 1 / (2 * (y : ℝ) ^ 2)) :
    ∃ i : ℕ, (ξ.convergent i).num = x ∧ (ξ.convergent i).den = y := by
  have hy' : (0 : ℤ) < y := by exact_mod_cast hy
  have hc := Int.isCoprime_iff_nat_coprime.mp hxy
  have hd : ((x : ℚ) / y).den = y := by
    exact_mod_cast Rat.den_div_eq_of_coprime hy' hc
  have hn : ((x : ℚ) / y).num = x := by simpa using Rat.num_div_eq_of_coprime hy' hc
  obtain ⟨i, hi⟩ := Real.exists_rat_eq_convergent (q := (x : ℚ) / y) (ξ := ξ)
    (by rw [hd]; push_cast; exact h)
  exact ⟨i, by rw [← hi]; exact hn, by rw [← hi]; exact hd⟩

/-- Small values of |a x^4 - b y^4| force x/y among the convergents
to the finite dyadic approximation used by the search. -/
theorem small_fraction {a b x y T u : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hy : 0 < y) (hxy : x.Coprime y) (hab : 3 ≤ a * b)
    (hd : |(a : ℤ) * x ^ 4 - b * y ^ 4| ≤ 2 * x * y)
    (hT : 256 * y ^ 2 ≤ T) (hf : a * u ^ 4 ≤ b * T ^ 4) (hg : b * T ^ 4 < a * (u + 1) ^ 4) :
    ∃ i : ℕ, ((u / T : ℝ).convergent i).num = x ∧ ((u / T : ℝ).convergent i).den = y := by
  apply fraction_found hy hxy.isCoprime
  rw [Int.cast_natCast]
  exact small_gap (a := a) (b := b) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast hab) (by exact_mod_cast hd) (by exact_mod_cast hT)
    (by positivity) (by exact_mod_cast hf) (by exact_mod_cast hg)

theorem large_approximation {x y n r h : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hn : 0 < n)
    (hlarge : 2 * x * y < n) (he : r * y - n * h = x) :
    |r / n - h / y| < 1 / (2 * y ^ 2) := by
  have hsub : r / n - h / y = x / (n * y) := by rw [← he]; field_simp
  rw [hsub, abs_of_nonneg (by positivity)]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_right hlarge hy]

/-- If n is large, a CRT root r = x/y (mod n) determines a convergent.
The remainder x and its paired denominator y are recovered exactly. -/
theorem large_fraction {x y n r : ℕ} {h : ℤ} (hx : 0 < x)
    (hy : 0 < y) (hxy : x.Coprime y) (hlarge : 2 * x * y < n)
    (he : (r : ℤ) * y - n * h = x) :
    ∃ i : ℕ, ((r / n : ℝ).convergent i).den = y ∧
      (r : ℤ) * y - n * ((r / n : ℝ).convergent i).num = x := by
  have hc : IsCoprime h (y : ℤ) := by
    have h₁ : IsCoprime ((r : ℤ) * y - n * h) (y : ℤ) := he.symm ▸ hxy.isCoprime
    rw [sub_eq_neg_add] at h₁
    exact ((IsCoprime.neg_left_iff _ _).mp h₁.of_add_mul_right_left).of_mul_left_right
  have hn : 0 < n := by omega
  have hnear := large_approximation (r := r) (h := h) (x := x) (y := y) (n := n)
    (by positivity) (by positivity) (by positivity) (by exact_mod_cast hlarge)
    (by exact_mod_cast he)
  obtain ⟨i, hi, hd⟩ := fraction_found hy hc hnear
  exact ⟨i, hd, by rw [hi]; exact he⟩

#print axioms fraction_found
#print axioms small_fraction
#print axioms large_approximation
#print axioms large_fraction
#print axioms fourth_separation
#print axioms close_fourths
#print axioms root_precision
#print axioms small_gap
#print axioms positive_sum
end PowerSumCert
