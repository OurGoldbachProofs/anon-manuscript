module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

public import GRHPillars.OscEnvelope
public import GRHPillars.OscTranslate

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars.Sharp
noncomputable section
open Complex Filter MeasureTheory Set Metric
open scoped Topology Classical

open Contour
variable {X Y a t : ℝ} {q : ℕ} [NeZero q]

def localCost : ℝ := 2160 * variationConstant + 1792 * pointConstant

def variationCost : ℝ := 32 * localCost * 13

theorem localCost_pos : 0 < localCost := by
  have hv := variationConstant_pos
  have hp := point_pos
  unfold localCost
  positivity

theorem variationCost_pos : 0 < variationCost := by
  have := localCost_pos
  unfold variationCost
  positivity

/-- In the product difference, pair the derivative of the kernel with the
pointwise estimate and the unmodified kernel with the local pole estimate. -/
theorem product_variation (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (hX : 8 ≤ X) (ht : t ∈ Icc (a-1/8) (a+1/8)) :
    ‖spec X (B χ X) t - spec X (B χ X) (t+gap X)‖ ≤
      (2160 * envelope X a) * ‖B χ X (t+gap X) - B χ X t‖ +
      7168 * pointConstant * logHeight q a * envelope X a := by
  have hk : ‖K X t‖ ≤ 2160 * envelope X a := by
    simpa only [show (4:ℝ)*540 = 2160 by norm_num] using
      near_decay hX ht (norm_nonneg (K X t)) (ramp_decay hX t)
  have hd : ‖K X (t+gap X) - K X t‖ ≤ 4 * (448 * gap X) * envelope X a :=
    near_decay hX ht (norm_nonneg _) (kernel_variation hX t)
  rw [norm_sub_rev]
  change ‖B χ X (t+gap X) * K X (t+gap X) - B χ X t * K X t‖ ≤ _
  rw [show B χ X (t+gap X) * K X (t+gap X) - B χ X t * K X t =
    K X t * (B χ X (t+gap X) - B χ X t) +
    B χ X (t+gap X) * (K X (t+gap X) - K X t) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right hk (norm_nonneg _)) ?_
  calc
    _ ≤ ‖B χ X (t+gap X)‖ * (4 * (448 * gap X) * envelope X a) :=
      mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    _ = 1792 * (‖B χ X (t+gap X)‖ * gap X) * envelope X a := by ring
    _ ≤ 1792 * (4 * pointConstant * logHeight q a) * envelope X a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (shifted_bound hg χ hX ht)
        (by norm_num)) (env_pos X a).le
    _ = _ := by ring

theorem spec_local (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (hX : 8 ≤ X) (a : ℝ) :
    (∫ t in Icc (a-1/8) (a+1/8), ‖spec X (B χ X) t - spec X (B χ X) (t+gap X)‖) ≤
      localCost * (logHeight q a * envelope X a) := by
  let S := Icc (a-1/8) (a+1/8)
  let b := B χ X
  let A := spec X b
  let f := fun t : ℝ => ‖b (t+gap X) - b t‖
  let k := 7168 * pointConstant * logHeight q a * envelope X a
  have hb : Continuous b := cont_B hg χ hX
  have hc : Continuous A := cont_spec hX hb
  have hi : Integrable (fun t => ‖A t - A (t+gap X)‖) (volume.restrict S) :=
    (hc.sub (hc.comp (continuous_id.add continuous_const))).norm.integrableOn_Icc
  have hf : Integrable f (volume.restrict S) :=
    ((hb.comp (continuous_id.add continuous_const)).sub hb).norm.integrableOn_Icc
  have hk : Integrable (fun _ => k) (volume.restrict S) := continuous_const.integrableOn_Icc
  have hw := hf.const_mul (2160 * envelope X a)
  refine (setIntegral_mono_on hi (hw.add hk) measurableSet_Icc
    (fun t ht => product_variation hg χ hX ht)).trans ?_
  change (∫ t in S, 2160 * envelope X a * f t + k) ≤ _
  rw [integral_add hw hk, integral_const_mul, setIntegral_const,
    show volume.real S = 1/4 by rw [Real.volume_real_Icc, max_eq_left (by linarith)]; ring,
    smul_eq_mul]
  have hv : (∫ t in S, f t) ≤ variationConstant * logHeight q a :=
    (local_variation_explicit hg).2 q χ (gap X) (gap_pos hX) (gap_eighth hX) a
  have he := env_pos X a
  exact (add_le_add (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2160 * envelope X a))
    le_rfl).trans_eq (by unfold k localCost; ring)

/-- An L¹ estimate for the vertical difference with no extra logarithm. -/
theorem spec_variation (hg : PrimitiveGRH) (hX : 8 ≤ X) (hY : X ≤ Y)
    (hq : (q:ℝ) ≤ Y) (χ : DirichletCharacter ℂ q) :
    (∫ t : ℝ, ‖spec X (B χ X) t - spec X (B χ X) (t+gap X)‖) ≤
      variationCost * L Y ^ 2 := by
  let A := spec X (B χ X)
  have hc : Continuous A := cont_spec hX (cont_B hg χ hX)
  have hi : Integrable A := int_spec hg χ hX
  have hm := localCost_pos
  have hy : 0 < L Y := zero_lt_one.trans_le (one_L (hX.trans hY))
  have hx : L X ≤ L Y := Real.log_le_log (by linarith) (by linarith : 3*X ≤ 3*Y)
  have hc' : Continuous (fun t => ‖A t - A (t+gap X)‖) :=
    (hc.sub (hc.comp (continuous_id.add continuous_const))).norm
  refine (weighted_variation (A := localCost * (13 * L Y)) hX (by positivity) _
    hc' (fun _ => norm_nonneg _) (hi.sub (hi.comp_add_right (gap X))).norm ?_).trans ?_
  · intro a
    exact (spec_local hg χ hX a).trans
      ((mul_le_mul_of_nonneg_left (env_height hX hY hq a) hm.le).trans_eq (by ring))
  · exact (mul_le_mul_of_nonneg_left hx
      (by positivity : 0 ≤ 32 * (localCost * (13 * L Y)))).trans_eq (by unfold variationCost; ring)


end
end GRHPillars.Sharp
