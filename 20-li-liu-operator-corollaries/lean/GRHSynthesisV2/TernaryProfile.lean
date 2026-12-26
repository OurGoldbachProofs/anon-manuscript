module

/- The Mellin synthesis follows GRHSynthesis.TernaryProfile (Apache-2.0).
   Integrate the local mean square before applying Plancherel. -/
public import GRHSynthesisV2.TernaryWindow
public import GRHSynthesisV2.TernaryLocal

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

namespace GRHSynthesisV2.Ternary
noncomputable section
open GRHPillars GRHPillars.Sharp GRHPillars.Me MeasureTheory Set
open scoped Classical

open GRHCanon.Ternary (weights)

theorem profile (hg : PrimitiveGRH) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X T : ℝ} (hx : 100 ≤ X) (hL : 61 ≤ L X)
    (hT : 11 ≤ T) (htu : 10^8*T ≤ X) (htq : ((q:ℝ)*(2+T))^2 ≤ 1000 * X) :
    ∃ G D : ℝ → ℂ,
      (∀ x : ℝ, 0 < x → HasDerivAt G (D x) x) ∧
      ContinuousOn D (Ioi 0) ∧
      (∫ x in Ioc (X/8) (2*X), ‖D x‖^2) ≤ 1/4 * L X^4 * T ∧
      (∫ x in Ioc (X/8) (2*X), ‖cumul (charCoeff χ) x - G x‖^2) ≤
        5/4 * L X^4 * X^2 / T := by
  let A := spec X (B χ X)
  let c := line X
  let F := (Icc (-T) T).indicator A
  let G := synth c F
  have hX : 8 ≤ X := by linarith
  have hc1 : c ≤ 1 := by unfold c; linarith [(line_mem hX).2]
  have hT0 : 0 < T := by linarith
  have ha : 0 < X / 8 := by linarith
  have hab : X/8 ≤ 2*X := by linarith
  have hA : Integrable A := int_spec hg χ hX
  have hF : Integrable F := hA.indicator measurableSet_Icc
  obtain ⟨hi,h2,hmass,h2',hmass'⟩ := window hx hL hT htq (cont_B hg χ hX) hA
    (local_mean hg χ hX hL)
  refine ⟨G, synth (c-1) (mult c F), fun x hx => synth_deriv hc1 hF hi hx,
    synth_cont (c-1) hi, ?_, ?_⟩
  · rw [← intervalIntegral.integral_of_le hab]
    have hD := GRHCanon.Ternary.synth_energy (c := c-1) ha hab hi h2 (by norm_num : (0:ℝ) ≤ 5/18)
      (fun x hx => (weights hX x hx).1.trans (by norm_num))
    refine hD.trans ((mul_le_mul_of_nonneg_left hmass (by norm_num : (0:ℝ) ≤ 5/18)).trans ?_)
    linarith only [show 0 ≤ L X^4 * T by positivity]
  · have hS := GRHCanon.Ternary.synth_energy (c := c) ha hab (hA.sub hF) h2'
      (by positivity : 0 ≤ 10/9*X^2)
      (fun x hx => (weights hX x hx).2.trans_eq (by ring))
    have he : (∫ x in X/8..2*X, ‖synth c A x - G x‖^2) ≤
        109/90 * amplitude 0 X^2 * X^2 / T := by
      calc
        _ = ∫ x in X/8..2*X, ‖synth c (A-F) x‖^2 := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hab]
          intro x hx
          exact congrArg (fun z : ℂ => ‖z‖^2) (synth_sub c hA hF (ha.trans_le hx.1))
        _ ≤ _ := hS.trans ((mul_le_mul_of_nonneg_left hmass' (by positivity : 0 ≤ 10/9*X^2)).trans_eq
          (by unfold amplitude; ring))
    refine (GRHCanon.Ternary.high_bulk (w := charCoeff χ) hX (synth_cont _ hA) (synth_cont _ hF)
      (fun _ hu => sharp_error hg hX χ hu) he).trans ?_
    rw [← mul_div_assoc, add_div' _ _ _ hT0.ne', div_le_div_iff_of_pos_right hT0]
    unfold amplitude
    have h24 : 61^2 * L X ^ 2 ≤ L X ^ 4 := by
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 61)
        hL 2) (sq_nonneg _)).trans_eq (by ring)
    linarith only [mul_le_mul_of_nonneg_right h24 (sq_nonneg X),
      mul_le_mul_of_nonneg_left htu (show 0 ≤ L X^2*X by positivity),
      show 0 ≤ L X^4*X^2 by positivity]

end
end GRHSynthesisV2.Ternary
