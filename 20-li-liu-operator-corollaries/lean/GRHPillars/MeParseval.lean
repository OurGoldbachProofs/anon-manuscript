module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

/- Adapted from CentralZeroDensity (Apache-2.0). Changed namespace and imports. -/

/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from PlancherelMellinPrimeKit, lines 27–93.
-/
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
open Complex Real Set Filter MeasureTheory FourierTransform
open scoped Topology ENNReal

/-- Plancherel's identity for functions in `L¹(ℝ) ∩ L²(ℝ)`, bridging Mathlib's concrete
`VectorFourier.fourierIntegral` (`𝓕 f`) with the Hilbert-space isometry `Lp.norm_fourier_eq`. -/
theorem plancherel_L1_L2 (f : ℝ → ℂ) (h1 : Integrable f) (h2 : MemLp f 2) :
    MemLp (𝓕 f) 2 ∧ ∫ x, ‖𝓕 f x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  let F := h2.toLp f
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) h1
  have hLF : MemLp (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) 2 := Lp.memLp _
  have hae : 𝓕 f =ᵐ[volume] (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) := by
    apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
      (hLF.locallyIntegrable (by norm_num))
    intro g hg hgc
    have hg' : ContDiff ℝ (⊤ : ℕ∞) (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
    have hgc' : HasCompactSupport (fun x => (g x : ℂ)) :=
      hgc.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
    let G : SchwartzMap ℝ ℂ := hgc'.toSchwartzMap hg'
    have hGx (x : ℝ) : G x = (g x : ℂ) := rfl
    have e1 : ∫ x, g x • 𝓕 f x = ∫ x, f x * 𝓕 G x := by
      have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
        (L := innerₛₗ ℝ) (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (f := f) (g := fun x => G x)
        Real.continuous_fourierChar continuous_inner h1 G.integrable
      have h' : ∫ ξ, 𝓕 f ξ • G ξ = ∫ x, f x • 𝓕 (fun x => G x) x := by
        have hl (x : ℝ) :
            VectorFourier.fourierIntegral Real.fourierChar volume (innerₛₗ ℝ).flip
              (fun x => G x) x = 𝓕 (fun x => G x) x := by
          rw [Real.fourier_eq]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          change Real.fourierChar (-(inner ℝ x y)) • G y =
            Real.fourierChar (-(inner ℝ y x)) • G y
          rw [real_inner_comm]
        simp only [hl] at h
        exact h
      calc
        _ = ∫ ξ, 𝓕 f ξ • G ξ := by
          congr 1; ext x; rw [hGx, Complex.real_smul, smul_eq_mul, mul_comm]
        _ = _ := by rw [h']; rfl
    have e2 := congrArg (fun T => T G) (Lp.fourier_toTemperedDistribution_eq F)
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at e2
    rw [e1]
    have e3 : ∫ x, f x * 𝓕 G x = ∫ x, 𝓕 G x • F x := by
      apply integral_congr_ae
      filter_upwards [h2.coeFn_toLp] with x hx
      rw [hx, smul_eq_mul, mul_comm]
    rw [e3, e2]
    congr 1
  have key (G : Lp ℂ 2 (volume : Measure ℝ)) : ∫ x, ‖G x‖ ^ 2 = ‖G‖ ^ 2 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) G
    rw [L2.inner_def] at h
    have hh : ∫ x, inner ℂ (G x) (G x) = ((∫ x, ‖G x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      congr 1; ext x
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hh] at h
    have h' := congrArg Complex.re h
    simpa [← Complex.ofReal_pow] using h'
  have n1 : ∫ x, ‖𝓕 f x‖ ^ 2 = ∫ x, ‖(𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) x‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    rw [hx]
  have n2 : ∫ x, ‖F x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
  refine ⟨hLF.ae_eq hae.symm, ?_⟩
  rw [n1, key, Lp.norm_fourier_eq, ← key, n2]

end GRHPillars
