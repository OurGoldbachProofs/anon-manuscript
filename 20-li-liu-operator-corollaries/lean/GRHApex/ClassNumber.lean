module

public import GRHDeepExtSuite
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units Filter Real GRHPillars
open scoped Topology

variable (K : Type*) [Field K] [NumberField K] {d : ℕ} [NeZero d]

/-- Comparing residues only needs the factorization to the right of 1. -/
theorem residue_L_one (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1)
    (hf : ∀ s : ℂ, 1 < s.re → dedekindZeta K s = riemannZeta s * χ.LFunction s) :
    χ.LFunction 1 = (dedekindZeta_residue K : ℂ) := by
  have hc : Tendsto Complex.ofReal (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have hc' : Tendsto Complex.ofReal (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hc,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_ne_one.mpr (ne_of_gt hx)
  have hz := (riemannZeta_residue_one.comp hc').mul
    (((DirichletCharacter.differentiable_LFunction hχ).continuous.tendsto 1).comp hc)
  rw [one_mul] at hz
  apply tendsto_nhds_unique hz
  apply (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [Function.comp_apply, hf _ (show 1 < (x : ℂ).re from hx), mul_assoc]

namespace IQ

variable [IsTotallyComplex K]

theorem one_complex (h : Module.finrank ℚ K = 2) : nrComplexPlaces K = 1 := by
  rw [IsTotallyComplex.finrank] at h
  omega

private theorem empty_det {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (h : IsEmpty ι) : |A.det| = 1 := by rw [Matrix.det_isEmpty, abs_one]

theorem regulator_one (h : Module.finrank ℚ K = 2) : regulator K = 1 := by
  have hc : Fintype.card (InfinitePlace K) = 1 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero,
      one_complex K h, zero_add]
  have hu := Fintype.card_eq_one_iff.mp hc
  obtain ⟨w,hw⟩ := hu
  have hempty : IsEmpty {v : InfinitePlace K // v ≠ dirichletUnitTheorem.w₀} :=
    ⟨fun v => v.2 ((hw v.val).trans (hw _).symm)⟩
  rw [regulator_eq_det']
  classical
  apply empty_det
  exact hempty

omit [IsTotallyComplex K] in
theorem torsion_bounds (h : Module.finrank ℚ K = 2) :
    2 ≤ torsionOrder K ∧ torsionOrder K ≤ 8 := by
  refine ⟨Nat.le_of_dvd (torsionOrder_pos K) (even_torsionOrder K).two_dvd,?_⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : torsion K, orderOf μ = torsionOrder K :=
    IsCyclic.exists_ofOrder_eq_natCard
  rw [← IsPrimitiveRoot.iff_orderOf, ← IsPrimitiveRoot.coe_submonoidClass_iff,
    ← IsPrimitiveRoot.coe_units_iff] at hμ
  have hm := hμ.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have ht := hm.lcm_totient_le_finrank hm (Polynomial.cyclotomic.irreducible_rat
    (by simpa using torsionOrder_pos K))
  rw [Nat.lcm_self, h] at ht
  exact (GRHApplications.Linnik.le_two_totient_sq _).trans
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left ht 2))

theorem formula (h : Module.finrank ℚ K = 2) (hd : discr K = -(d:ℤ))
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1)
    (hf : ∀ s : ℂ, 1 < s.re → dedekindZeta K s = riemannZeta s * χ.LFunction s) :
    (classNumber K : ℝ) = (torsionOrder K : ℝ) / 2 * (√(d:ℝ) / π) * ‖χ.LFunction 1‖ := by
  rw [residue_L_one K χ hχ hf,Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (dedekindZeta_residue_pos K),dedekindZeta_residue_def,
    IsTotallyComplex.nrRealPlaces_eq_zero, one_complex K h, regulator_one K h, hd]
  have h0 := NeZero.pos d
  have hw := torsionOrder_pos K
  push_cast
  rw [abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
  field_simp

theorem bounds (hg : PrimitiveGRH) (h : Module.finrank ℚ K = 2) (hd : discr K = -(d:ℤ))
    (h2 : 2 ≤ d) (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1)
    (hf : ∀ s : ℂ, 1 < s.re → dedekindZeta K s = riemannZeta s * χ.LFunction s) :
    √(d:ℝ) / (400 * π * log (log (3 * (d:ℝ)))) ≤ (classNumber K : ℝ) ∧
    (classNumber K : ℝ) ≤ (1600 / π) * √(d:ℝ) * log (log (3 * (d:ℝ))) := by
  rw [formula K h hd χ hχ hf]
  have hw : (2 : ℝ) ≤ torsionOrder K := by exact_mod_cast (torsion_bounds K h).1
  have hw' : (torsionOrder K : ℝ) ≤ 8 := by exact_mod_cast (torsion_bounds K h).2
  obtain ⟨hl,hu⟩ := GRHDeepExt.littlewood_explicit χ hg h2 hχ
  constructor
  · calc
      _ = (√(d:ℝ) / π) * (1 / (400 * log (log (3 * (d:ℝ))))) := by ring
      _ ≤ (√(d:ℝ) / π) * ‖χ.LFunction 1‖ := mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) (by linarith)) (norm_nonneg _)
  · calc
      _ ≤ 8 / 2 * (√(d:ℝ) / π) * ‖χ.LFunction 1‖ := by gcongr
      _ ≤ 8 / 2 * (√(d:ℝ) / π) * (400 * log (log (3 * (d:ℝ)))) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by ring

end IQ
end
end GRHApex
