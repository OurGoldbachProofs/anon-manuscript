module

public import GRHDeep.MovingAverage
public import GRHDeep.BinarySpectrum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open GRHPillars MeasureTheory Set Filter
open scoped Classical

namespace Local
open Sharp intervalIntegral
variable {A : ℝ → ℂ} {X M h : ℝ}

/-- Full energy for the term arising from the variation of the localizing factor. -/
lemma base_energy (hX : 8 ≤ X) (hi : Integrable A)
    (hb : ∀ t, ‖A t‖ ≤ M / (1+|t|)) :
    (∫ x in X/4..3*X/2, ‖synth (line X) A x‖^2) ≤ 1600*M^2*X^2 := by
  have hi' := (tail_integrable (show (0:ℝ) < 1 by norm_num)).const_mul (M^2)
  have hs (t : ℝ) : ‖A t‖^2 ≤ M^2 * tailWeight 1 t := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hb t) 2).trans_eq ?_
    rw [tailWeight, show (-1:ℝ)-1 = -2 by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_two, div_pow, div_eq_mul_inv]
  obtain ⟨h2,he⟩ := Me.spectral_majorant hi hi' hs
  rw [MeasureTheory.integral_const_mul, tail_mass (by norm_num : (0:ℝ) < 1)] at he
  have hc := line_mem hX
  have hu := Me.synth_energy (c := line X) (by linarith : 0 < X/4) (by linarith : X/4 ≤ 3*X/2)
    hi h2 (by positivity : 0 ≤ 800*X^2)
    (fun x hx => (Me.weights (by linarith : 0 < X) (by linarith : 0 ≤ line X)
      (by linarith : line X ≤ 1) (line_cost hX) x ⟨by linarith [hx.1],by linarith [hx.2]⟩).2)
  exact hu.trans ((mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 800*X^2)).trans_eq (by ring))

lemma restrict_sq {F : ℝ → ℂ} (hc : ContinuousOn F (Ioi 0))
    (hX : 8 ≤ X) (hh : 0 < h) (hu : h ≤ X/2) :
    (∫ x in X/4..3*X/2+h, ‖F x‖^2) ≤ ∫ x in X/8..2*X, ‖F x‖^2 :=
  integral_mono_interval (by linarith) (by linarith) (by linarith)
    (Eventually.of_forall fun _ => sq_nonneg _)
    (cont_int (hc.norm.pow 2) (by linarith) (by linarith))

lemma square_add (z w : ℂ) : ‖z+w‖^2 ≤ 2*‖z‖^2 + 2*‖w‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2).trans
    (by nlinarith only [sq_nonneg (‖z‖-‖w‖)])

/-- Split at X/h. Both the derivative on the central band and the two tail
translates cost O(h X M²). -/
lemma increment_energy (hX : 8 ≤ X) (hh : 0 < h) (hu : h ≤ X/2)
    (hi : Integrable A) (hM : 0 < M) (hb : ∀ t, ‖A t‖ ≤ M / (1+|t|)) :
    (∫ x in X/4..3*X/2, ‖synth (line X) A (x+h) - synth (line X) A x‖^2) ≤
      64000*M^2*h*X := by
  have hp : 0 < X/4 := by linarith
  have hX0 : 0 < X := by linarith
  have he : X/4 ≤ 3*X/2 := by linarith
  have ht : 1 ≤ X/h := (one_le_div hh).mpr (by linarith)
  obtain ⟨G,D,_,hd,hc,hlo,hhi⟩ := Binary.mellin_split X (line X) (X/h) M A hX
    (line_mem hX).1 (by linarith [(line_mem hX).2]) (line_cost hX) ht hM hi hb
  let F := synth (line X) A
  have hf : ContinuousOn F (Ioi 0) := Me.synth_cont _ hi
  have hg : ContinuousOn G (Ioi 0) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have htail := step_energy (hf.sub hg) hp he hh.le ((restrict_sq (hf.sub hg) hX hh hu).trans hhi)
  have hdif := (derivative_energy hd hc hp he hh).trans
    (mul_le_mul_of_nonneg_left ((restrict_sq hc hX hh hu).trans hlo) (sq_nonneg _))
  have ig := step_int hg hp he hh.le
  have it := step_int (hf.sub hg) hp he hh.le
  refine (integral_mono_on he (step_int hf hp he hh.le)
    ((ig.const_mul 2).add (it.const_mul 2)) (fun x _ => ?_)).trans ?_
  · have h' := square_add (G (x+h)-G x) ((F (x+h)-G (x+h)) - (F x-G x))
    rw [show G (x+h)-G x + ((F (x+h)-G (x+h)) - (F x-G x)) = F (x+h)-F x by ring] at h'
    exact h'
  rw [intervalIntegral.integral_add (ig.const_mul _) (it.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hdif (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left htail (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by field_simp; ring)

lemma undo_factor {s t u v : ℂ} {d : ℝ} (hu : 1/400 ≤ ‖u‖) (hv : 1/400 ≤ ‖v‖)
    (hd : ‖u-v‖ ≤ d) :
    ‖s-t‖^2 ≤ 320000 * ‖u*s-v*t‖^2 + 320000 * (400*d)^2 * ‖v*t‖^2 := by
  have hu' := mul_le_mul_of_nonneg_right hu (norm_nonneg (s-t))
  rw [← norm_mul, show u*(s-t) = u*s-v*t+(v-u)*t by ring] at hu'
  have ht : ‖t‖ ≤ 400 * ‖v*t‖ := by
    rw [norm_mul]
    linarith only [mul_le_mul_of_nonneg_right hv (norm_nonneg t)]
  have hn := hu'.trans (norm_add_le _ _)
  rw [norm_mul, norm_sub_rev v u] at hn
  have h' := hn.trans (add_le_add_right (mul_le_mul hd ht (norm_nonneg _) ((norm_nonneg _).trans hd)) _)
  have hsq := pow_le_pow_left₀ (by positivity) h' 2
  linarith only [hsq,sq_nonneg (‖u*s-v*t‖ - 400*d*‖v*t‖)]

/-- Recover true increments after demodulation. -/
theorem remove_factor {F B : ℝ → ℂ} (hf : ContinuousOn F (Ioi 0))
    (he : ∀ x, 0 < x → synth (line X) B x = factor X x * F x)
    (hX : 8 ≤ X) (hh : 0 < h) (hu : h ≤ X/2)
    (hi : Integrable B) (hM : 0 < M) (hb : ∀ t, ‖B t‖ ≤ M / (1+|t|)) :
    (∫ x in X/4..3*X/2, ‖F (x+h) - F x‖^2) ≤ 10^16 * M^2 * h * X := by
  have hp : 0 < X/4 := by linarith
  have hX0 : 0 < X := by linarith
  have hx : X/4 ≤ 3*X/2 := by linarith
  let k := 320000 * (400 * (4*h/X))^2
  have hk : 0 ≤ k := by unfold k; positivity
  have hc := Me.synth_cont (line X) hi
  have hi₁ := (step_int hc hp hx hh.le).const_mul 320000
  have hi₂ : IntervalIntegrable (fun x => k * ‖synth (line X) B x‖^2) volume (X/4) (3*X/2) :=
    (cont_int (hc.norm.pow 2) hp hx).const_mul k
  refine (integral_mono_on hx (step_int hf hp hx hh.le) (hi₁.add hi₂) ?_).trans ?_
  · intro x hx'
    have hxp := hp.trans_le hx'.1
    rw [he x hxp, he (x+h) (by positivity)]
    exact undo_factor (factor_lower hX (by linarith [hx'.1]) (by linarith [hx'.2]))
      (factor_lower hX hx'.1 (by linarith [hx'.2])) (factor_shift hX hx'.1 hh.le)
  rw [intervalIntegral.integral_add hi₁ hi₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (increment_energy hX hh hu hi hM hb)
    (by norm_num : (0:ℝ) ≤ 320000)) (mul_le_mul_of_nonneg_left (base_energy hX hi hb) hk)).trans ?_
  rw [show k * (1600*M^2*X^2) = 320000 * 1600^2 * 1600 * M^2 * h^2 by
    unfold k; field_simp; ring]
  linarith only [mul_le_mul_of_nonneg_left (by linarith : h ≤ X) (show 0 ≤ M^2*h by positivity),
    show 0 ≤ M^2*h*X by positivity]

end Local
end
end GRHDeep
