import EffectiveZeroSpacingAndShortPrimes.ZeroSpacingInterfaces
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveZeroSpacingAndShortPrimes

noncomputable def logScale (P d : ℝ) := Real.log (P/d)

noncomputable def valueCeiling (P d : ℝ) :=
  (1/2 + 10000 / logScale P d) * P / logScale P d

noncomputable def argumentCeiling (P d : ℝ) :=
  (1/4 + 10000 / logScale P d) * P / logScale P d

theorem scale_identity (P d : ℝ) (hp : 0 < P) (hd : 0 < d) :
    d * Real.exp (logScale P d) = P := by
  rw [logScale, Real.exp_log (div_pos hp hd)]
  field_simp

theorem body_budget (P d U : ℝ) (hd : 0 < d) (h : d * Real.exp U = P)
    (hu : 4 ≤ U) : d ≤ P / U^2 := by
  have h2 := Real.add_one_le_exp (U / 4)
  have ha : U ≤ Real.exp (U / 2) := by
    rw [show U / 2 = U / 4 + U / 4 by ring, Real.exp_add]
    nlinarith [sq_nonneg (U - 4)]
  have hb : U^2 ≤ Real.exp U := by
    rw [show Real.exp U = Real.exp (U / 2) * Real.exp (U / 2) by
      rw [← Real.exp_add]; congr 1; ring]
    nlinarith
  have up : 0 < U := by linarith
  rw [le_div_iff₀ (by positivity), ← h]
  exact mul_le_mul_of_nonneg_left hb hd.le

theorem edge_budget (P d U : ℝ) (hd : 0 < d) (h : d * Real.exp U = P)
    (hu : 4 ≤ U) : d * Real.exp (U/2) ≤ 16 * (P / U^2) := by
  have hp : 0 < U := by linarith
  have ha : U^2 ≤ 16 * Real.exp (U/2) := by
    rw [show U / 2 = U / 4 + U / 4 by ring, Real.exp_add]
    nlinarith [Real.add_one_le_exp (U/4)]
  rw [← h, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ d * Real.exp (U/2) by positivity)
  rw [show Real.exp U = Real.exp (U/2) * Real.exp (U/2) by
    rw [← Real.exp_add]; congr 1; ring]
  linarith

theorem spectrum_budget (P d U base core edge pole : ℝ) (hd : 0 < d)
    (h : d * Real.exp U = P) (hu : 4 ≤ U)
    (hb : base ≤ 1000*d) (hc : core ≤ 100*d*Real.exp (U/2))
    (he : edge ≤ 2000*d*Real.exp U / U^2) (hp : pole ≤ 2000*d*Real.exp U / U^2) :
    base + core + edge + pole ≤ 10000 * P / U^2 := by
  have hm := body_budget P d U hd h hu
  have hn := edge_budget P d U hd h hu
  rw [mul_assoc, h, mul_div_assoc] at he hp
  rw [mul_div_assoc]
  linarith

theorem prime_degree {ι : Type} (s : Finset ι) (coeff weights Λ : ι → ℝ) (d : ℝ)
    (hb : ∀ n ∈ s, |coeff n| ≤ d * Λ n) (hw : ∀ n ∈ s, 0 ≤ weights n) :
    |∑ n ∈ s, coeff n * weights n| ≤ d * ∑ n ∈ s, Λ n * weights n := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro n hn
  rw [abs_mul, abs_of_nonneg (hw n hn), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb n hn) (hw n hn)

theorem critical_value (P d v S M base core edge pole : ℝ)
    (hp : 0 < P) (hd : 0 < d) (hu : 4 ≤ logScale P d)
    (hlog : v ≤ P - S / 2 + base)
    (hminor : M ≤ S)
    (hgw : 2*P - 2*P / (2 * logScale P d) - 2*(core + edge + pole) ≤ M)
    (hb : base ≤ 1000*d) (hc : core ≤ 100*d*Real.exp (logScale P d/2))
    (he : edge ≤ 2000*d*Real.exp (logScale P d) / logScale P d^2)
    (hr : pole ≤ 2000*d*Real.exp (logScale P d) / logScale P d^2) :
    v ≤ valueCeiling P d := by
  have b := spectrum_budget _ _ _ _ _ _ _ hd (scale_identity _ _ hp hd) hu hb hc he hr
  have hz : 0 < logScale P d := by linarith
  have e : valueCeiling P d = (2*P / (2 * logScale P d))/2 +
      10000 * P / logScale P d^2 := by unfold valueCeiling; field_simp
  rw [e]
  linarith

theorem argument_bound (P d S f plus minus base core edge pole : ℝ)
    (hp : 0 < P) (hd : 0 < d) (hu : 4 ≤ logScale P d)
    (hre : |S - f| ≤ base) (hbds : minus ≤ f ∧ f ≤ plus)
    (hplus : plus ≤ P / (4 * logScale P d) + core + edge + pole)
    (hminus : -minus ≤ P / (4 * logScale P d) + core + edge + pole)
    (hb : base ≤ 1000*d) (hc : core ≤ 100*d*Real.exp (logScale P d/2))
    (he : edge ≤ 2000*d*Real.exp (logScale P d) / logScale P d^2)
    (hr : pole ≤ 2000*d*Real.exp (logScale P d) / logScale P d^2) :
    |S| ≤ argumentCeiling P d := by
  have b := spectrum_budget _ _ _ _ _ _ _ hd (scale_identity _ _ hp hd) hu hb hc he hr
  have hz : 0 < logScale P d := by linarith
  have e : argumentCeiling P d = P / (4 * logScale P d) +
      10000 * P / logScale P d^2 := by unfold argumentCeiling; field_simp
  rw [e, abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hre
  constructor <;> linarith [hbds.1,hbds.2]

theorem zeta_rescale (P L U V a : ℝ) (hu : 4 ≤ U) (hv : U ≤ V)
    (hl : 0 < L) (hp : P ≤ L + 1) (hp0 : 0 < P) (hlu : U ≤ L)
    (ha : 0 ≤ a) (hb : a ≤ 1) :
    (a + 10000 / V) * P / V ≤ (a + 20001 / U) * L / U := by
  have hu0 : 0 < U := by linarith
  have hv0 : 0 < V := by linarith
  calc
    _ ≤ (a + 10000 / U) * (L+1) / U := by gcongr
    _ ≤ _ := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hb hu0.le]

end EffectiveZeroSpacingAndShortPrimes
