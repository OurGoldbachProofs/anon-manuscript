import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Digit

/-- If the 7/2-moment is at least one and the total square mass is
    at most 10/9, all entries except the largest have modulus below 1/2.
    Here m and t are square roots of moduli. -/
theorem small_entry (m t : ℝ) (hm : 0 ≤ m)
    (h₁ : (9:ℝ)/10 ≤ m^3) (h₂ : m^4+t^4 ≤ 10/9) :
    t^2 < 1/2 := by
  have h : (193:ℝ)/200 < m := by
    by_contra! h
    have he := pow_le_pow_left₀ hm h 3
    linarith only [he,h₁]
  have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 193/200) h.le 4
  by_contra! hn
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hn 2
  linarith only [he,h',h₂]

/-- Strict monotonicity on the small branch of the constrained stationarity equation. -/
theorem small_strict (a b l : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b^2 ≤ 1/2) (hl : (9:ℝ)/10 ≤ l) :
    a^2*(l-a^3) < b^2*(l-b^3) := by
  have hp := ha.trans_lt hab
  have h₀ : b < 71/100 := by nlinarith only [hb]
  have h₁ := pow_le_pow_left₀ hp.le h₀.le 3
  have h₂ : 0 < 2*l-5*b^3 := by linarith only [hl,h₁]
  have h₃ : 0 < b^2-a^2 := by nlinarith only [mul_pos (sub_pos.mpr hab) (add_pos_of_pos_of_nonneg hp ha)]
  have h₄ : 0 ≤ (b-a)^2*(3*b^3+6*a*b^2+4*a^2*b+2*a^3) := by positivity
  linarith only [mul_pos h₂ h₃,h₄]

theorem small_unique (a b l : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a^2 ≤ 1/2) (hb' : b^2 ≤ 1/2) (hl : (9:ℝ)/10 ≤ l)
    (he : a^2*(l-a^3) = b^2*(l-b^3)) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact ((small_strict a b l ha h hb' hl).ne he).elim
  · exact h
  exact ((small_strict b a l hb h ha' hl).ne he.symm).elim

/-- The two-support local maximum after normalizing the total square mass.
    d is the number of small entries, t the common small modulus. -/
theorem extremal_shape (d t m : ℝ) (hd : 0 < d) (ht : 0 ≤ t)
    (h₁ : m = d*t) (h₂ : m^2+d*t^2 = (d+1)/d) :
    m = 1 ∧ d*t = 1 := by
  have he : (d+1)*((d*t)^2-1) = 0 := by
    rw [h₁] at h₂
    linear_combination (eq_div_iff hd.ne').mp h₂
  have hp := (mul_eq_zero.mp he).resolve_left (by positivity)
  have h : d*t = 1 := by nlinarith only [hp,mul_nonneg hd.le ht]
  exact ⟨h₁.trans h,h⟩

/-- Entrywise inverse-image bounds may use different maximizing arguments
    in the two output columns. -/
theorem two_columns {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (A B C M x y : ℝ) (h₁ : ∑ i ∈ s, f i ≤ A) (h₂ : ∑ i ∈ s, g i ≤ B)
    (h : A+B ≤ C) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 ≤ M) (hxm : x ≤ M) (hym : y ≤ M) :
    ∑ i ∈ s, (f i*x+g i*y) ≤ C*M := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  linarith only [mul_le_mul_of_nonneg_right h₁ hx, mul_le_mul_of_nonneg_right h₂ hy,
    mul_le_mul_of_nonneg_left hxm ha, mul_le_mul_of_nonneg_left hym hb,
    mul_le_mul_of_nonneg_right h hm]

/-- Decimal power budget with spare room for the prefix multiplicity. -/
theorem decimal_budget (r t a : ℚ)
    (hr : r ≤ 200338/1000000) (ht : t ≤ 1784/1000000)
    (ha : a ≤ 302/1000) :
    let y := (1:ℚ) - 1/10000
    let saving := 5/32 - 3*r/4
    1-y+y*(1+t+2*(52/100000)-saving/2)+(19/64)*(1-y) < 1-1/20000 ∧
    a*(1-y)+y*(1+t+2*(52/100000)-saving/2)+(19/64)*(1-y) < 1-1/20000 := by
  dsimp
  constructor <;> linarith

end Digit
#print axioms Digit.small_entry
#print axioms Digit.small_strict
#print axioms Digit.small_unique
#print axioms Digit.extremal_shape
#print axioms Digit.two_columns
#print axioms Digit.decimal_budget
