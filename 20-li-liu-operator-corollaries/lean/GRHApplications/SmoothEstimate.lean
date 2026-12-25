module

/- Adapted from GRHPillars.OscEnvelope and OscEstimate (Apache-2.0).
   The fixed decay envelope makes the integrated variation cost linear in log X. -/

public import GRHApplications.SmoothKernel

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications.Smooth
noncomputable section
open Complex Filter MeasureTheory Set GRHPillars GRHPillars.Sharp GRHPillars.Contour
variable {X a t : ℝ} {q : ℕ} [NeZero q]

def spectrum (X : ℝ) (b : ℝ → ℂ) (t : ℝ) : ℂ := b t * kernel X t

lemma cont_wide (hX : 8 ≤ X) {B : ℝ → ℂ} (hb : Continuous B) : Continuous (spectrum X B) := by
  have hw := show (0:ℝ) < 1 from zero_lt_one
  apply hb.mul
  refine continuous_iff_continuousAt.mpr fun t =>
    (Perron.kernel_analytic (by norm_num : (0:ℝ) < 1) hw ((line X : ℂ)+t*I)
      (by simp; linarith [(line_mem hX).1])).continuousAt.comp
        (f := fun u : ℝ => (line X : ℂ)+u*I) (by fun_prop)

theorem integrable_wide (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q) (hX : 8 ≤ X) :
    Integrable (spectrum X (B χ X)) := by
  have hd : 0 < line X - 1/2 := sub_pos.mpr (line_mem hX).1
  have hp := point_pos
  apply line_integrable (q := q) (A := pointConstant * (1 + (line X-1/2)⁻¹))
    (line_mem hX).1 (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 1) (by positivity)
    (cont_B hg χ hX)
  intro t
  rw [mul_right_comm]
  exact bound_B hg χ hX t

/-- In the product difference, pair the derivative of the kernel with the
pointwise estimate and the unmodified kernel with the local pole estimate. -/
theorem product_difference (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (hX : 8 ≤ X) (ht : t ∈ Icc (a-1/8) (a+1/8)) :
    ‖spectrum X (B χ X) t - spectrum X (B χ X) (t+gap X)‖ ≤
      (2160 * envelope 8 a) * ‖B χ X (t+gap X) - B χ X t‖ +
      7168 * pointConstant * logHeight q a * envelope 8 a := by
  have hk : ‖kernel X t‖ ≤ 2160 * envelope 8 a := by
    have he := (wide_bounds hX t).2
    refine (to_envelope (b := 45) ht (norm_nonneg _) ?_).trans ?_
    · rw [sq, ← mul_assoc]
      exact he
    · exact mul_le_mul_of_nonneg_right (by norm_num) (env_pos 8 a).le
  have hd : ‖kernel X (t+gap X) - kernel X t‖ ≤ 4 * (448 * gap X) * envelope 8 a :=
    to_envelope ht (norm_nonneg _) (wide_variation hX t)
  rw [norm_sub_rev]
  change ‖B χ X (t+gap X) * kernel X (t+gap X) - B χ X t * kernel X t‖ ≤ _
  rw [show B χ X (t+gap X) * kernel X (t+gap X) - B χ X t * kernel X t =
    kernel X t * (B χ X (t+gap X) - B χ X t) +
    B χ X (t+gap X) * (kernel X (t+gap X) - kernel X t) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right hk (norm_nonneg _)) ?_
  calc
    _ ≤ ‖B χ X (t+gap X)‖ * (4 * (448 * gap X) * envelope 8 a) :=
      mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    _ = 1792 * (‖B χ X (t+gap X)‖ * gap X) * envelope 8 a := by ring
    _ ≤ 1792 * (4 * pointConstant * logHeight q a) * envelope 8 a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (shifted_bound hg χ hX ht)
        (by norm_num)) (env_pos 8 a).le
    _ = _ := by ring

theorem wide_local (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (hX : 8 ≤ X) (a : ℝ) :
    (∫ t in Icc (a-1/8) (a+1/8), ‖spectrum X (B χ X) t - spectrum X (B χ X) (t+gap X)‖) ≤
      localCost * (logHeight q a * envelope 8 a) := by
  let S := Icc (a-1/8) (a+1/8)
  let b := B χ X
  let A := spectrum X b
  let f := fun t : ℝ => ‖b (t+gap X) - b t‖
  let k := 7168 * pointConstant * logHeight q a * envelope 8 a
  have hb : Continuous b := cont_B hg χ hX
  have hc : Continuous A := cont_wide hX hb
  have hi : Integrable (fun t => ‖A t - A (t+gap X)‖) (volume.restrict S) :=
    (hc.sub (hc.comp (continuous_id.add continuous_const))).norm.integrableOn_Icc
  have hf : Integrable f (volume.restrict S) :=
    ((hb.comp (continuous_id.add continuous_const)).sub hb).norm.integrableOn_Icc
  have hk : Integrable (fun _ => k) (volume.restrict S) := continuous_const.integrableOn_Icc
  have hw := hf.const_mul (2160 * envelope 8 a)
  refine (setIntegral_mono_on hi (hw.add hk) measurableSet_Icc
    (fun t ht => product_difference hg χ hX ht)).trans ?_
  change (∫ t in S, 2160 * envelope 8 a * f t + k) ≤ _
  rw [integral_add hw hk, integral_const_mul, setIntegral_const,
    show volume.real S = 1/4 by rw [Real.volume_real_Icc, max_eq_left (by linarith)]; ring,
    smul_eq_mul]
  have hv : (∫ t in S, f t) ≤ variationConstant * logHeight q a :=
    (local_variation_explicit hg).2 q χ (gap X) (gap_pos hX) (gap_eighth hX) a
  have he := env_pos 8 a
  exact (add_le_add (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2160 * envelope 8 a))
    le_rfl).trans_eq (by unfold k localCost; ring)

/-- The contour shift is still 1/(4 log(3X)). The height envelope can now
use a fixed scale of eight, since the kernel has two powers of decay. -/
theorem wide_variation_L1 (hg : PrimitiveGRH) (hX : 8 ≤ X)
    (hq : (q:ℝ) ≤ X) (χ : DirichletCharacter ℂ q) :
    (∫ t : ℝ, ‖spectrum X (B χ X) t - spectrum X (B χ X) (t+gap X)‖) ≤
      24 * variationCost * L X := by
  let A := spectrum X (B χ X)
  have hc : Continuous A := cont_wide hX (cont_B hg χ hX)
  have hi : Integrable A := integrable_wide hg χ hX
  have hm := localCost_pos
  have hx : 0 < L X := zero_lt_one.trans_le (one_L hX)
  have hc' : Continuous (fun t => ‖A t - A (t+gap X)‖) :=
    (hc.sub (hc.comp (continuous_id.add continuous_const))).norm
  refine (weighted_variation (A := localCost * (13 * L X)) (le_refl (8:ℝ)) (by positivity) _
    hc' (fun _ => norm_nonneg _) (hi.sub (hi.comp_add_right (gap X))).norm ?_).trans ?_
  · intro a
    exact (wide_local hg χ hX a).trans
      ((mul_le_mul_of_nonneg_left (env_height le_rfl hX hq a) hm.le).trans_eq (by ring))
  · have he : L 8 ≤ 24 := (Real.log_le_self (by norm_num : (0:ℝ) ≤ 3*8)).trans (by norm_num)
    exact (mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ 32 * (localCost * (13 * L X)))).trans_eq (by unfold variationCost; ring)

end
end GRHApplications.Smooth
