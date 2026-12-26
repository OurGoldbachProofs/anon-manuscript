module

/- The averaging argument is from GRHPillars.OscWeight, and the kernel
   comparison adapts GRHApplications.SmoothEstimate (Apache-2.0). -/
public import GRHSynthesisV2.RootDisk

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.RootSieve
noncomputable section
open GRHPillars GRHPillars.Sharp GRHApplications.Smooth MeasureTheory Set
open scoped Classical
variable {X Y a t : ℝ} {q : ℕ} [NeZero q]

/-- Average over centres rather than discretizing the height axis. Every point
has multiplicity exactly one quarter with respect to this averaging. -/
theorem averaged {A : ℝ} (_ha : 0 < A) (f : ℝ → ℝ)
    (hf : Continuous f) (hn : ∀ t, 0 ≤ f t) (hi : Integrable f)
    (hl : ∀ a : ℝ, (∫ t in Icc (a-1/8) (a+1/8), f t) ≤ A * tailWeight (1/2) a) :
    (∫ t, f t) ≤ 16 * A := by
  let J := Icc (-1/8 : ℝ) (1/8)
  let F := fun (u a : ℝ) => f (a + u)
  have hJ : volume.real J = 1 / 4 := by unfold J; rw [Real.volume_real_Icc]; norm_num
  have hF : Integrable (Function.uncurry F) ((volume.restrict J).prod volume) := by
    have hcont : Continuous (Function.uncurry F) := hf.comp (continuous_snd.add continuous_fst)
    refine (integrable_prod_iff hcont.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun u => hi.comp_add_right u), ?_⟩
    simp only [Function.uncurry, F, Real.norm_eq_abs, abs_of_nonneg (hn _),
      integral_add_right_eq_self f]
    exact integrable_const _
  have hshift (a : ℝ) : (∫ u in J, F u a) = ∫ t in Icc (a-1/8) (a+1/8), f t := by
    let g := (Icc (a-1/8) (a+1/8)).indicator f
    have he (u : ℝ) : J.indicator (fun v => F v a) u = g (a+u) := by
      have : u ∈ J ↔ a + u ∈ Icc (a-1/8) (a+1/8) := by
        simp only [J, mem_Icc]
        constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
      by_cases hu : u ∈ J
      · exact (indicator_of_mem hu _).trans (indicator_of_mem (this.mp hu) f).symm
      · exact (indicator_of_notMem hu _).trans (indicator_of_notMem (this.not.mp hu) f).symm
    rw [← integral_indicator (s := J) measurableSet_Icc]
    simp_rw [he]
    rw [integral_add_left_eq_self g, integral_indicator measurableSet_Icc]
  have h := integral_mono hF.integral_prod_right ((tail_integrable (by norm_num : (0:ℝ) < 1/2)).const_mul A)
    (fun a => (hshift a).le.trans (hl a))
  change (∫ a, ∫ u in J, F u a) ≤ ∫ a, A * tailWeight (1/2) a at h
  rw [← integral_integral_swap hF, integral_const_mul, tail_mass (by norm_num : (0:ℝ) < 1/2)] at h
  simp only [F, integral_add_right_eq_self f, setIntegral_const, hJ, smul_eq_mul] at h
  linarith

def decay (a : ℝ) := ((1+|a|)^2)⁻¹

theorem nearby {k b : ℝ} (ht : t ∈ Icc (a-1/8) (a+1/8)) (hk : 0 ≤ k)
    (h : k * (1+|t|)^2 ≤ b) : k ≤ 4/3*b * decay a := by
  have hu : 1+|a| ≤ 9/8 * (1+|t|) := by
    have : |a| ≤ |t| + 1/8 := abs_le.mpr
      ⟨by linarith [ht.2,neg_le_abs t],by linarith [ht.1,le_abs_self t]⟩
    linarith [abs_nonneg t]
  rw [decay,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) hk,h,
    mul_nonneg hk (sq_nonneg (1+|t|))]

theorem height_tail (hY : 12 ≤ L Y) (hq : (q:ℝ) ≤ Y) (a : ℝ) :
    height q a * decay a ≤ 2 * L Y * tailWeight (1/2) a := by
  let u := 1 + |a|
  have hu : 1 ≤ u := le_add_of_nonneg_right (abs_nonneg a)
  have hu₀ : 0 < u := by linarith
  have hq₀ : (0:ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_neZero q)
  have hy : 0 < Y := hq₀.trans_le hq
  have h : height q a ≤ 2 * L Y * u^(1/2:ℝ) := by
    have ht : 2000 * (q:ℝ) * (2 + |a|) ≤ 2^11 * (3 * Y) * u := by
      calc
        _ ≤ 2000 * Y * (2*u) := by gcongr; unfold u; linarith [abs_nonneg a]
        _ ≤ _ := by linarith only [mul_nonneg hy.le hu₀.le]
    refine (Real.log_le_log (by positivity) ht).trans ?_
    rw [Real.log_mul (by positivity) hu₀.ne',Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    push_cast
    have h₁ := Real.one_le_rpow hu (by norm_num : (0:ℝ) ≤ 1/2)
    have h₂ := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu₀ (1/2))
    rw [Real.log_rpow hu₀] at h₂
    have h₃ := mul_nonneg (sub_nonneg.mpr hY) (sub_nonneg.mpr h₁)
    unfold L at hY h₃ ⊢
    linarith only [h₁,h₂,h₃,hY, Real.log_two_lt_d9]
  refine (mul_le_mul_of_nonneg_right h (by unfold decay; positivity : 0 ≤ decay a)).trans_eq ?_
  rw [mul_assoc]
  congr 1
  change u ^ (1/2 : ℝ) * (u^2)⁻¹ = u ^ (-1-(1/2:ℝ))
  rw [← Real.rpow_two, ← Real.rpow_neg hu₀.le,← Real.rpow_add hu₀]
  norm_num

theorem product_difference (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (hX : 8 ≤ X) (hL : 12 ≤ L X) (ht : t ∈ Icc (a-1/8) (a+1/8)) :
    ‖spectrum X (B χ X) t - spectrum X (B χ X) (t+gap X)‖ ≤
      (60 * decay a) * ‖B χ X (t+gap X) - B χ X t‖ +
      11400 * height q a * decay a := by
  have hd₀ : 0 ≤ decay a := by unfold decay; positivity
  have hk : ‖kernel X t‖ ≤ 60 * decay a := by
    have he := (wide_bounds hX t).2
    refine (nearby (b := 45) ht (norm_nonneg _) ?_).trans_eq ?_
    · rw [sq, ← mul_assoc]
      exact he
    · ring
  have hd : ‖kernel X (t+gap X) - kernel X t‖ ≤ 600 * gap X * decay a :=
    (nearby ht (norm_nonneg _) (wide_variation hX t)).trans
      (mul_le_mul_of_nonneg_right (by linarith [gap_pos hX]) hd₀)
  rw [norm_sub_rev]
  change ‖B χ X (t+gap X) * kernel X (t+gap X) - B χ X t * kernel X t‖ ≤ _
  rw [show B χ X (t+gap X) * kernel X (t+gap X) - B χ X t * kernel X t =
    kernel X t * (B χ X (t+gap X) - B χ X t) +
    B χ X (t+gap X) * (kernel X (t+gap X) - kernel X t) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right hk (norm_nonneg _)) ?_
  refine (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (shifted hg χ hX hL ht) hd₀]

theorem segment (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (hX : 8 ≤ X) (hL : 12 ≤ L X) (a : ℝ) :
    (∫ t in Icc (a-1/8) (a+1/8), ‖spectrum X (B χ X) t - spectrum X (B χ X) (t+gap X)‖) ≤
      19050 * (height q a * decay a) := by
  let S := Icc (a-1/8) (a+1/8)
  let b := B χ X
  let A := spectrum X b
  let f := fun t : ℝ => ‖b (t+gap X) - b t‖
  let k := 11400 * height q a * decay a
  have hb : Continuous b := cont_B hg χ hX
  have hc : Continuous A := cont_wide hX hb
  have hi : Integrable (fun t => ‖A t - A (t+gap X)‖) (volume.restrict S) :=
    (hc.sub (hc.comp (continuous_id.add continuous_const))).norm.integrableOn_Icc
  have hf : Integrable f (volume.restrict S) :=
    ((hb.comp (continuous_id.add continuous_const)).sub hb).norm.integrableOn_Icc
  have hk : Integrable (fun _ => k) (volume.restrict S) := continuous_const.integrableOn_Icc
  have hw := hf.const_mul (60 * decay a)
  refine (setIntegral_mono_on hi (hw.add hk) measurableSet_Icc
    (fun t ht => product_difference hg χ hX hL ht)).trans ?_
  change (∫ t in S, 60 * decay a * f t + k) ≤ _
  rw [integral_add hw hk, integral_const_mul, setIntegral_const,
    show volume.real S = 1/4 by rw [Real.volume_real_Icc, max_eq_left (by linarith)]; ring,
    smul_eq_mul]
  have hv : (∫ t in S, f t) ≤ 270 * height q a := segment_variation hg χ hX a
  have hd₀ : 0 ≤ decay a := by unfold decay; positivity
  exact (add_le_add (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 60 * decay a))
    le_rfl).trans_eq (by unfold k; ring)

theorem variation (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (hX : 8 ≤ X) (hL : 12 ≤ L X) (hY : X ≤ Y) (hq : (q:ℝ) ≤ Y) :
    (∫ t : ℝ, ‖spectrum X (B χ X) t - spectrum X (B χ X) (t+gap X)‖) ≤
      609600 * L Y := by
  let A := spectrum X (B χ X)
  have hc : Continuous A := cont_wide hX (cont_B hg χ hX)
  have hi : Integrable A := integrable_wide hg χ hX
  have hy : 12 ≤ L Y := hL.trans (Real.log_le_log (by linarith) (by linarith))
  have hc' : Continuous (fun t => ‖A t - A (t+gap X)‖) :=
    (hc.sub (hc.comp (continuous_id.add continuous_const))).norm
  refine (averaged (A := 19050 * (2 * L Y)) (by linarith) _ hc'
    (fun _ => norm_nonneg _) (hi.sub (hi.comp_add_right (gap X))).norm ?_).trans_eq (by ring)
  intro a
  exact (segment hg χ hX hL a).trans
    ((mul_le_mul_of_nonneg_left (height_tail hy hq a) (by norm_num : (0:ℝ) ≤ 19050)).trans_eq
      (by ring))

end
end GRHSynthesisV2.RootSieve
