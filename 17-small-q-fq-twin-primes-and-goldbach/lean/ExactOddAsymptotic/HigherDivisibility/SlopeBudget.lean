import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.HigherDivisibility

/-- Write T for the positive gain in the numerator of the slope. -/
theorem normalised_cut (p u v T : ℚ) :
    p*(p-1)*(v-u) < (p+1+T)*(1-u-v) ↔
    (p*p+1+T)*(v-u) < (p+1+T)*(1-2*u) := by
  constructor <;> intro h <;> linarith only [h]

theorem slope_improves (p T : ℚ) (hp : 5 ≤ p) (ht : 0 < T) :
    (p+1)*(p*p+1+T) < (p+1+T)*(p*p+1) := by
  have h : 0 < p*(p-1)*T := mul_pos (mul_pos (by linarith) (by linarith)) ht
  linarith only [h]

/-- The variable b is m/(p-1), e is a small multiple of b. -/
theorem extended_lengths (p b e a l m s Δ : ℚ) (hp : 5 ≤ p)
    (he : 0 < e) (hb : 8*p*e < b)
    (ha : a = b-e) (hl : p*l = b+2*p*e) (hm : m = (p-1)*b)
    (hs : 2*s = (p-1)*e)
    (hd : b+2*p*e < Δ) (hu : p*Δ < (p+1)*b+p*e) :
    0 < s ∧ s+(p-1)*a < m ∧
    a < p*l ∧ p*l < Δ ∧ Δ < a+l ∧ p*l < s+(p-1)*a ∧
    m+a-p*l-s > 0 ∧ Δ+a+s-p*l > 0 := by
  have hp0 : 0 < p := by linarith
  have hpe : 5*e ≤ p*e := by nlinarith
  have hb0 : 0 < b := by linarith
  have hb1 : 5*b ≤ p*b := by nlinarith
  have h1 : Δ < a+l := by
    apply lt_of_mul_lt_mul_left _ hp0.le
    rw [ha]
    linarith
  rw [ha] at h1
  rw [ha, hm]
  refine ⟨?_, ?_, ?_, ?_, h1, ?_, ?_, ?_⟩ <;> linarith

theorem fixed_residue_ceiling (p a l m s Δ : ℚ)
    (hp : 5 ≤ p) (hs : 0 ≤ s) (ha : s+(p-1)*a < m)
    (hl : p*l ≤ a) (hd : Δ < a+l) :
    p*(p-1)*Δ < (p+1)*m := by
  have h : p*Δ < (p+1)*a := by nlinarith
  have i := mul_lt_mul_of_pos_left h (show 0 < p-1 by linarith)
  have j := mul_lt_mul_of_pos_left (show (p-1)*a < m by linarith)
    (show 0 < p+1 by linarith)
  linarith only [i,j]

theorem coset_ceiling (p a l m Δ : ℚ) (hp : 5 ≤ p)
    (ha : (p-1)*a < m) (hl : (p-1)*l ≤ a) (hd : Δ < a+l) :
    (p-1)^2 * Δ < p*m := by
  have h : (p-1)*Δ < p*a := by nlinarith
  have i := mul_lt_mul_of_pos_left h (show 0 < p-1 by linarith)
  have j := mul_lt_mul_of_pos_left ha (show 0 < p by linarith)
  linarith only [i,j]

theorem high_projection_cost (mass saving cost : ℚ) (hs : 0 ≤ saving)
    (h : mass*cost ≤ 1) : mass*saving*cost ≤ saving := by
  nlinarith [mul_le_mul_of_nonneg_right h hs]

theorem fifth_target : (5-1 : ℚ)^2 * (1/3) > 5 := by norm_num

theorem small_entropy : (13:ℕ)^26 < 108^3*(3^3*10^10)^2 := by decide +kernel

theorem large_entropy : (13:ℕ)^26 > 107^3*(3^3*10^10)^2 := by decide +kernel

theorem mark_gap : ((118:ℕ)^118*307^307)^2 >
    (65^65*53^53*71^71*236^236)^2*1051^71 := by decide +kernel

theorem mark_upper : ((118:ℕ)^118*307^307)^2 <
    (65^65*53^53*71^71*236^236)^2*1058^71 := by decide +kernel

end ExactOddAsymptotic.HigherDivisibility
