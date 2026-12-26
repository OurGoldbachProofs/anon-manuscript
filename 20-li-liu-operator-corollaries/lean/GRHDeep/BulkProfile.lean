module

public import GRHDeep.BoxAverage

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open GRHPillars MeasureTheory Set Filter
open scoped Classical

namespace Local
open Sharp

/-- Recover a differentiable low part from the moving mean. The profile
controls the bulk on the whole block without imposing pointwise cut bounds. -/
theorem bulk_profile (hg : PrimitiveGRH) (N : ℕ) (hN : 16 ≤ N) (T : ℝ)
    (hT : 1 ≤ T) (htu : T ≤ 4*N) (q : ℕ) [NeZero q] (hq : (q:ℝ) ≤ 4*N)
    (χ : DirichletCharacter ℂ q) :
    ∃ G D : ℝ → ℂ, (∀ x ∈ Icc (N:ℝ) (6*N), HasDerivAt G (D x) x) ∧
      ContinuousOn D (Icc (N:ℝ) (6*N)) ∧
      (∫ x in Ioc (N:ℝ) (6*N), ‖D x‖^2) ≤ 10^44 * Real.log (3*(N:ℝ))^2 * T ∧
      (∫ x in Ioc (N:ℝ) (6*N), ‖cumul (charCoeff χ) x - G x‖^2) ≤
        10^44 * Real.log (3*(N:ℝ))^2 * (N:ℝ)^2 / T := by
  let a : ℝ := N
  have ha : 4 ≤ a := by unfold a; exact_mod_cast (show 4 ≤ N by omega)
  have ha0 : 0 < a := by linarith
  have ht : 0 < T := by linarith
  let h := a/T
  have hh : 0 < h := by unfold h; positivity
  have hu : h ≤ a := div_le_self ha0.le hT
  let F := perronPrefix a χ
  let G := box a h F
  let S := Ioc a (6*a)
  let l := Real.log (3*a)
  have hc : ContinuousOn F (Ioi 0) := prefix_cont hg ha χ
  have hG : ContinuousOn G (Icc a (6*a)) :=
    fun x hx => (box_diff hc ha0 hh hx.1).continuousAt.continuousWithinAt
  have hF := hc.mono (show Icc a (6*a) ⊆ Ioi 0 from fun _ hx => ha0.trans_le hx.1)
  refine ⟨G,slope h F,fun x hx => box_diff hc ha0 hh hx.1,slope_cont hc ha0 hh _,?_,?_⟩
  · change (∫ x in S, ‖h⁻¹ • (F (x+h)-F x)‖^2) ≤ 10^44*l^2*T
    simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), mul_pow, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (prefix_energy hg ha hq χ hh hu) (sq_nonneg _)).trans ?_
    change h⁻¹ ^ 2 * (10^40 * l^2 * h * a) ≤ _
    rw [show h⁻¹ ^ 2 * (10^40 * l^2 * h * a) = 10^40*l^2*T by unfold h; field_simp]
    gcongr <;> norm_num
  have hi := box_energy (b := 6*a) hc ha0 hh (K := 10^40*l^2*h*a) (fun u hu' =>
    (prefix_energy hg ha hq χ hu'.1 (hu'.2.trans hu)).trans (by
      unfold l
      gcongr
      exact hu'.2))
  have hk : IntegrableOn (fun _ => 32*l^2) S := integrableOn_const (by unfold S; simp)
  have he : IntegrableOn (fun x => ‖F x-G x‖^2) S :=
    ((hF.sub hG).norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hb (x : ℝ) (hx : x ∈ S) :
      ‖cumul (charCoeff χ) x - G x‖^2 ≤ 32*l^2 + 2*‖F x - G x‖^2 := by
    have hp : ‖cumul (charCoeff χ) x - F x‖ ≤ 4*l :=
      prefix_diff hg ha χ hx.1.le (by linarith [hx.2])
    refine (sq_diff _ (F x) _).trans ?_
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hp 2]
  have hc' : IntegrableOn (fun x => cumul (charCoeff χ) x - G x) S :=
    ((cumul_int _ ha0.le).sub hG.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hi' : IntegrableOn (fun x => ‖cumul (charCoeff χ) x - G x‖^2) S := by
    apply Integrable.mono' (hk.add (he.const_mul 2)) (hc'.aestronglyMeasurable.norm.pow 2)
    filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet S from measurableSet_Ioc)]
      with x hx
    simp only [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
    exact hb x hx
  refine (setIntegral_mono_on hi' (hk.add (he.const_mul 2)) measurableSet_Ioc hb).trans ?_
  simp only [Pi.add_apply,integral_add hk (he.const_mul 2),integral_const_mul,setIntegral_const,
    smul_eq_mul]
  rw [show volume.real S = 5*a by
    rw [Real.volume_real_Ioc_of_le (by linarith : a ≤ 6*a)]; ring]
  change 32*(5*a*l^2) + 2*(∫ x in S, ‖F x-G x‖^2) ≤ 10^44*l^2*a^2/T
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  unfold h
  have ht' : T ≤ 4*a := htu
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right ht' (sq_nonneg l),
    mul_nonneg ha0.le (sq_nonneg l)]

end Local
end
end GRHDeep
