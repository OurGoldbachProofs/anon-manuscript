module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

public import GRHPillars.SharpSum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars.Sharp
noncomputable section
open MeasureTheory Set

/-- Average over centres rather than discretizing the height axis. Every point
has multiplicity exactly one quarter with respect to this averaging. -/
theorem weighted_variation {X A : ℝ} (hX : 8 ≤ X) (_ha : 0 < A) (f : ℝ → ℝ)
    (hf : Continuous f) (hn : ∀ t, 0 ≤ f t) (hi : Integrable f)
    (hl : ∀ a : ℝ, (∫ t in Icc (a-1/8) (a+1/8), f t) ≤ A * tailWeight (gap X) a) :
    (∫ t, f t) ≤ 32 * A * L X := by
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
  have h := integral_mono hF.integral_prod_right ((tail_integrable (gap_pos hX)).const_mul A)
    (fun a => (hshift a).le.trans (hl a))
  change (∫ a, ∫ u in J, F u a) ≤ ∫ a, A * tailWeight (gap X) a at h
  rw [← integral_integral_swap hF, integral_const_mul, tail_mass (gap_pos hX)] at h
  simp only [F, integral_add_right_eq_self f, setIntegral_const, hJ, smul_eq_mul] at h
  rw [gap, div_inv_eq_mul] at h
  linarith

end
end GRHPillars.Sharp
