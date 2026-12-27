import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveUnlikelyIntersections.AnalyticClassNumbers

/-- Absolute discriminant, class number and available lower bound for an L-value. -/
def ClassNumberFormula (q h L units : ℝ) : Prop :=
  2 * Real.pi * h = units * Real.sqrt q * L

def IntegratedTail (U L : ℝ) : Prop :=
  1 ≤ L * (Real.exp 3 * U)

def ImaginaryOrder (q h : ℝ) : Prop :=
  ∃ L w : ℝ, 2 ≤ w ∧ ClassNumberFormula q h L w ∧
    IntegratedTail (1 + 2*Real.log (10000*(1+Real.log q))) L

theorem from_integral {q h L w U : ℝ} (hw : 2 ≤ w)
    (f : ClassNumberFormula q h L w) (e : IntegratedTail U L) :
    Real.sqrt q ≤ (Real.pi * h) * (Real.exp 3 * U) := by
  have h₁ := mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg q)
  have h₂ := mul_le_mul_of_nonneg_left e (show 0 ≤ w*Real.sqrt q by
    exact mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  unfold ClassNumberFormula at f
  have h₃ := congrArg (· * (Real.exp 3 * U)) f
  linarith only [h₁, h₂, h₃]

theorem inverse_scale {q h z : ℝ} (hz : 0 < z)
    (eq : z^4 = q) (hcl : Real.sqrt q ≤ 320*h*z) :
    q ≤ (320*h)^4 := by
  have he : Real.sqrt q = z^2 := by
    rw [← eq, show z^4 = (z^2)^2 by ring, Real.sqrt_sq (sq_nonneg z)]
  rw [he, sq] at hcl
  have hl := le_of_mul_le_mul_right hcl hz
  rw [← eq]
  exact pow_le_pow_left₀ hz.le hl 4

theorem logarithmic_bound {q h : ℝ}
    (order : ImaginaryOrder q h) :
    Real.sqrt q ≤ Real.pi * h *
      (Real.exp 3 * (1 + 2*Real.log (10000*(1+Real.log q)))) := by
  obtain ⟨L, w, hw, f, he⟩ := order
  exact from_integral hw f he

theorem log_scale {q z : ℝ} (hq : (10:ℝ)^10 ≤ q) (hz : 0 < z) (eq : z^4 = q) :
    1 + 2*Real.log (10000*(1+Real.log q)) ≤ (5/2)*z := by
  have aux : (300 : ℝ) ≤ z := le_of_pow_le_pow_left₀ (n := 4) (by decide) hz.le
    (show (300:ℝ)^4 ≤ z^4 by rw [eq]; exact le_trans (by norm_num) hq)
  have h1 : 1 ≤ q := by linarith
  have lp : 0 < 1+Real.log q := by linarith [Real.log_nonneg h1]
  have ll := Real.log_le_log lp
    (show 1+Real.log q ≤ q by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < q)])
  have ld := Real.log_le_sub_one_of_pos (show 0 < z/4 by positivity)
  rw [Real.log_div hz.ne' (by norm_num)] at ld
  have hx := Real.log_le_log (by norm_num : (0:ℝ) < 10000)
    (show (10000:ℝ) ≤ 2^14 by norm_num)
  rw [Real.log_pow] at hx
  have he := congrArg Real.log eq
  rw [Real.log_pow] at he
  rw [Real.log_mul (by norm_num) lp.ne']
  norm_num at hx he
  linarith only [aux, ll, ld, hx, he, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem numeric_factor : Real.pi * Real.exp 3 ≤ 108 := by
  have e : Real.exp 3 ≤ 27 := by
    have e1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    have e2 := pow_le_pow_left₀ (Real.exp_pos 1).le e1 3
    norm_num at e2
    exact e2
  exact le_trans (mul_le_mul Real.pi_lt_four.le e (Real.exp_pos _).le (by norm_num))
    (by norm_num)

theorem effective_inversion {q h : ℝ} (hq : 1 ≤ q) (hh : 1 ≤ h)
    (order : ImaginaryOrder q h) : q ≤ (320*h)^4 := by
  by_cases small : q ≤ (10:ℝ)^10
  · have h₀ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 320)
      (show (320:ℝ) ≤ 320*h by linarith) 4
    exact small.trans (le_trans (by norm_num) h₀)
  let z := Real.sqrt (Real.sqrt q)
  have hz : 0 < z := Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos (by linarith))
  have eq : z^4 = q := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by linarith)]
  apply inverse_scale hz eq
  have hp : 0 ≤ h := by linarith
  apply le_trans (logarithmic_bound order)
  have h₁ := mul_le_mul_of_nonneg_left (log_scale (le_of_not_ge small) hz eq)
    (show 0 ≤ Real.pi * h * Real.exp 3 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right numeric_factor (show 0 ≤ h*z by positivity)
  linarith only [h₁, h₂, mul_nonneg hp hz.le]

theorem field_product {H D e L : ℕ} (deg : D ≤ e*L)
    (height : H ≤ (320*D)^4) :
    H ≤ (320*(e*L))^4 :=
  height.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ deg) 4)

end EffectiveUnlikelyIntersections.AnalyticClassNumbers

#print axioms EffectiveUnlikelyIntersections.AnalyticClassNumbers.from_integral
#print axioms EffectiveUnlikelyIntersections.AnalyticClassNumbers.inverse_scale
#print axioms EffectiveUnlikelyIntersections.AnalyticClassNumbers.logarithmic_bound
#print axioms EffectiveUnlikelyIntersections.AnalyticClassNumbers.log_scale
#print axioms EffectiveUnlikelyIntersections.AnalyticClassNumbers.numeric_factor
#print axioms EffectiveUnlikelyIntersections.AnalyticClassNumbers.effective_inversion
#print axioms EffectiveUnlikelyIntersections.AnalyticClassNumbers.field_product
