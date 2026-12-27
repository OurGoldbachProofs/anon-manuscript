import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NonAbelianChebotarevPrimes.RayleighTransfer

theorem cubicTail (a b c d h x : ℝ) (hd : 0 ≤ d) (hx : h ≤ x)
    (hq : 0 ≤ c+3*d*h) (hs : 0 ≤ b+2*c*h+3*d*h^2) :
    a+b*h+c*h^2+d*h^3 ≤ a+b*x+c*x^2+d*x^3 := by
  have hp := sub_nonneg.mpr hx
  linarith only [mul_nonneg hs hp, mul_nonneg hq (sq_nonneg (x-h)),
    mul_nonneg hd (pow_nonneg hp 3)]

theorem hankelBound (a b c d m₀ m₁ m₂ m₃ m₄ m₅ m₆ : ℝ) :
    a*(a*m₀+b*m₁+c*m₂+d*m₃) + b*(a*m₁+b*m₂+c*m₃+d*m₄) +
    c*(a*m₂+b*m₃+c*m₄+d*m₅) + d*(a*m₃+b*m₄+c*m₅+d*m₆) =
    a^2*m₀ + 2*a*b*m₁ + (2*a*c+b^2)*m₂ + (2*a*d+2*b*c)*m₃ +
      (2*b*d+c^2)*m₄ + 2*c*d*m₅ + d^2*m₆ := by ring

theorem tailBySquare {α : Type} (s : Finset α) (z w : α → ℝ)
    (P : ℝ → ℝ) (h : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hh : 0 < P h) (hm : ∀ t, h < t → P h ≤ P t) :
    (∑ i ∈ s, if h < z i then w i * P h ^ 2 else 0) ≤
      ∑ i ∈ s, w i * P (z i) ^ 2 := by
  apply Finset.sum_le_sum
  intro i hi
  split
  next hex =>
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le (hm _ hex) 2) (hw i hi)
  next => exact mul_nonneg (hw i hi) (sq_nonneg _)

theorem productThreshold (I J A R V D t loss : ℝ)
    (hI : 0 < I) (hR : 0 < R) (ht : 0 < t) (ha : 0 < A)
    (hv : 0 < V) (hd : 0 < D)
    (den : I ≤ V) (num : A * (1-loss) * V ≤ R * J)
    (tail : loss * D < D - t*R*D/A)
    : t < J/I := by
  have gain : t*R < A*(1-loss) := by
    have hc : t*R*D/A < D-loss*D := by linarith only [tail]
    have hp := (div_lt_iff₀ ha).mp hc
    apply (mul_lt_mul_iff_left₀ hd).mp
    linarith only [hp]
  rw [lt_div_iff₀ hI]
  apply (mul_lt_mul_iff_right₀ hR).mp
  linarith only [mul_lt_mul_of_pos_right gain hv, num,
    mul_le_mul_of_nonneg_left den (mul_pos ht hR).le]

theorem chordTransfer (I J A B c : ℝ) (hI : 0 < I) (hc : 0 < c)
    (hi : I = c*A) (hj : J = c*B) (h : 40001*A < 10000*B) :
    4 < J/I := by
  rw [lt_div_iff₀ hI, hi, hj]
  have ha := pos_of_mul_pos_right (hi ▸ hI : 0 < c*A) hc.le
  linarith only [mul_lt_mul_of_pos_left h hc, mul_pos hc ha]

end NonAbelianChebotarevPrimes.RayleighTransfer
