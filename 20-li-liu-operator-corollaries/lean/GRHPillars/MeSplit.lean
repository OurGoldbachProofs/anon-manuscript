module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

/- Adapted from CentralZeroDensity (Apache-2.0). Changed namespace and imports. -/

public import GRHPillars.MeBand
public import GRHPillars.MeEnergy

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open MeasureTheory Set Filter FourierTransform Complex
open scoped Topology

namespace Me

lemma scale_sq {X c x : ℝ} (hx : 0 < x) (hx2 : x ≤ 2*X)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hpow : X^(2*c) ≤ 100*X) :
    (x^c)^2 ≤ 400 * X := by
  have hX : 0 < X := by linarith
  have ht : (2:ℝ)^(2*c) ≤ 4 := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
      (by linarith : 2*c ≤ 2)
    norm_num [Real.rpow_two] at this
    exact this
  calc
    _ = x^(2*c) := by rw [mul_comm (2:ℝ), Real.rpow_mul hx.le, Real.rpow_two]
    _ ≤ (2*X)^(2*c) := Real.rpow_le_rpow hx.le hx2 (by positivity)
    _ = (2:ℝ)^(2*c) * X^(2*c) := Real.mul_rpow (by norm_num) hX.le
    _ ≤ 4 * (100 * X) := mul_le_mul ht hpow (by positivity) (by norm_num)
    _ = _ := by ring

lemma weights {X c : ℝ} (hX : 0 < X) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hpow : X^(2*c) ≤ 100*X) (x : ℝ) (hx : x ∈ Icc (X/8) (2*X)) :
    (x^(c-1))^2 * x ≤ 3200 ∧ (x^c)^2 * x ≤ 800 * X^2 := by
  have hx0 := (by positivity : 0 < X/8).trans_le hx.1
  have hs := scale_sq hx0 hx.2 hc hc1 hpow
  constructor
  · rw [Real.rpow_sub hx0, Real.rpow_one]
    calc
      _ = (x^c)^2 / x := by field_simp
      _ ≤ 3200 := (div_le_iff₀ hx0).mpr (by linarith only [hs, hx.1])
  · exact (mul_le_mul hs hx.2 hx0.le (by positivity)).trans_eq (by ring)

end Me

/-- Split the Mellin spectrum at height `T`. Its low part has a controlled
derivative, while the remaining part has small mean square on the whole scale. -/
theorem splitBound : SplitBound := by
  refine ⟨6400, by norm_num, ?_⟩
  intro X c T M A hX hc hc1 hpow hT hM hA h
  have hX0 : 0 < X := by linarith
  have hT0 := zero_lt_one.trans_le hT
  have hc0 : 0 ≤ c := by linarith
  have ha : 0 < X / 8 := by positivity
  have hab : X/8 ≤ 2*X := by linarith
  let B := (Icc (-T) T).indicator A
  have hB : Integrable B := hA.indicator measurableSet_Icc
  obtain ⟨hi, h2, hmass⟩ := Me.low_mass hc0 hc1 hM hT0 hA h
  refine ⟨synth c B, synth (c-1) (Me.mult c B), rfl,
    fun x hx => Me.synth_deriv hc1 hB hi hx, Me.synth_cont (c-1) hi, ?_, ?_⟩
  · have hD := Me.synth_energy (c := c-1) ha hab hi h2 (by norm_num : (0:ℝ) ≤ 3200)
      (fun x hx => (Me.weights hX0 hc0 hc1 hpow x hx).1)
    exact hD.trans ((mul_le_mul_of_nonneg_left hmass (by norm_num : (0:ℝ) ≤ 3200)).trans_eq
      (by ring))
  · obtain ⟨h2', hmass'⟩ := Me.high_mass hT0 hM hA h
    have hF := Me.synth_energy (c := c) ha hab (hA.sub hB) h2'
      (by positivity : 0 ≤ 800*X^2) (fun x hx => (Me.weights hX0 hc0 hc1 hpow x hx).2)
    calc
      _ = ∫ x in X/8..2*X, ‖synth c (A-B) x‖^2 := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hab]
        intro x hx
        exact congrArg (fun z : ℂ => ‖z‖^2) (Me.synth_sub c hA hB (ha.trans_le hx.1))
      _ ≤ _ := hF
      _ ≤ 800*X^2*(2*M^2/T) := mul_le_mul_of_nonneg_left hmass' (by positivity)
      _ = 1600 * M^2 * X^2 / T := by ring
      _ ≤ _ := by gcongr; norm_num

end
end GRHPillars
