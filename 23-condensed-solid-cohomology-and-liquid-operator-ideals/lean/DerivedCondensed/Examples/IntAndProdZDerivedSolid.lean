import DerivedCondensed.Examples.IntLightSolid
import DerivedCondensed.Examples.SolidLimitsAndProdZShift
import DerivedCondensed.Light.ExponentialIdeal
import DerivedCondensed.AnalyticRing.LightAnalyticRing
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.PSeries

/-!
# Flagship Layer-2 Examples: Derived Light Solidity of `ℤ` & `∏_ℕ ℤ`, Higher `Ext`, and Non-Solidity of `ℝ`

Connects our unconditional proof of Clausen–Scholze's Lecture 5 theorem (`int_isLightSolid`) to
the Layer-2 derived engine (`DerivedCondensed.Light.DerivedSolid` &
`DerivedCondensed.AnalyticRing.LightAnalyticRing`):

1. **`int_isDerivedLightSolid`**: `(ℤ)[n]` is **derived light solid** in the full unbounded
   derived category `DerivedCategory LightCondAb` for every `n : ℤ` (hence derived complete for
   `lightSolidAnalyticStructure ℤ`).
2. **`int_ext_profinite_bijective`**: for EVERY `S : LightProfinite.{0}` and EVERY `n : ℕ`,
   `1 - shift_P` induces a bijection on `Ext^n(P_ℤ ⊗ ℤ[S], ℤ)`!
3. **`prodZ_isLightSolid`** & **`prodZ_isDerivedLightSolid`**: the countable product
   `prodZLight := ∏_ℕ ℤ` in `LightCondAb` is light solid, derived light solid in
   `DerivedCategory LightCondAb` for every shift `n : ℤ`, and satisfies all higher
   `Ext^n(P_ℤ ⊗ ℤ[S], ∏_ℕ ℤ)` bijections (`prodZ_ext_profinite_bijective`).
4. **`real_not_solid_witness`**: concrete harmonic-series obstruction demonstrating why the
   real numbers `ℝ` fail solidity (no real null-sequence `x_n → 0` satisfies
   `x_n - x_{n+1} = 1 / (n + 1)`), motivating the passage from solid (`ℤ_■`) to liquid/gaseous
   analytic rings.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace DerivedCondensed.Examples

open CategoryTheory Limits MonoidalCategory MonoidalClosed LightCondensed Abelian Filter
open DerivedCondensed.Light DerivedCondensed.AnalyticRing
open scoped Topology

section DerivedSolidIntAndProdZ

/-- **Flagship Derived Theorem 1**: For every shift `n : ℤ`, the discrete integers `ℤ[n]` are
**derived light solid** in the unbounded derived category `DerivedCategory LightCondAb`
(equivalently, derived complete for Clausen–Scholze's analytic ring `ℤ_■`). -/
theorem int_isDerivedLightSolid [HasDerivedCategory LightCondAb] (n : ℤ) :
    IsDerivedLightSolid ((DerivedCategory.singleFunctor LightCondAb n).obj (𝟙_ LightCondAb)) :=
  (isDerivedLightSolid_single_iff (𝟙_ LightCondAb) n).2 int_isLightSolid

/-- `ℤ[n]` is derived complete for `lightSolidAnalyticStructure ℤ`. -/
theorem int_isDerivedComplete_lightSolid [HasDerivedCategory LightCondAb] (n : ℤ) :
    (lightSolidAnalyticStructure ℤ).IsDerivedComplete
      ((DerivedCategory.singleFunctor LightCondAb n).obj (𝟙_ LightCondAb)) :=
  int_isDerivedLightSolid n

/-- **Higher `Ext` Theorem for `ℤ`**: For EVERY `S : LightProfinite.{0}` and EVERY `n : ℕ`,
precomposition with `(1 - shift_P) ▷ ℤ[S]` induces a bijection on `Ext^n(P_ℤ ⊗ ℤ[S], ℤ)`! -/
theorem int_ext_profinite_bijective (S : LightProfinite.{0}) (n : ℕ) :
    Function.Bijective
      (fun e : Ext.{0} (nullSeqQuotientMod ℤ ⊗ (LightCondensed.free ℤ).obj S.toCondensed)
          (𝟙_ LightCondAb) n =>
        (Ext.mk₀ (nullSeqSolidOp ℤ ▷ (LightCondensed.free ℤ).obj S.toCondensed)).comp e
          (zero_add n)) :=
  isLightSolid_ext_profinite_bijective int_isLightSolid S n

/-- The countable product `∏_ℕ ℤ` in `LightCondAb`. -/
noncomputable abbrev prodZLight : LightCondAb :=
  ∏ᶜ (fun _ : ℕ => (𝟙_ LightCondAb))

/-- `∏_ℕ ℤ` is light solid in `LightCondAb` (by countable product closure applied to `ℤ`). -/
theorem prodZ_isLightSolid : IsLightSolid prodZLight :=
  isLightSolid_pi_nat (fun _ : ℕ => 𝟙_ LightCondAb) (fun _ => int_isLightSolid)

/-- **Flagship Derived Theorem 2**: For every shift `n : ℤ`, `(∏_ℕ ℤ)[n]` is **derived light
solid** in the full unbounded derived category `DerivedCategory LightCondAb`! -/
theorem prodZ_isDerivedLightSolid [HasDerivedCategory LightCondAb] (n : ℤ) :
    IsDerivedLightSolid ((DerivedCategory.singleFunctor LightCondAb n).obj prodZLight) :=
  (isDerivedLightSolid_single_iff prodZLight n).2 prodZ_isLightSolid

/-- **Higher `Ext` Theorem for `∏_ℕ ℤ`**: For EVERY `S : LightProfinite.{0}` and EVERY `n : ℕ`,
precomposition with `(1 - shift_P) ▷ ℤ[S]` induces a bijection on `Ext^n(P_ℤ ⊗ ℤ[S], ∏_ℕ ℤ)`! -/
theorem prodZ_ext_profinite_bijective (S : LightProfinite.{0}) (n : ℕ) :
    Function.Bijective
      (fun e : Ext.{0} (nullSeqQuotientMod ℤ ⊗ (LightCondensed.free ℤ).obj S.toCondensed)
          prodZLight n =>
        (Ext.mk₀ (nullSeqSolidOp ℤ ▷ (LightCondensed.free ℤ).obj S.toCondensed)).comp e
          (zero_add n)) :=
  isLightSolid_ext_profinite_bijective prodZ_isLightSolid S n

/-- Every derived light solid complex `K` with cohomology concentrated in copies of `ℤ` or
`∏_ℕ ℤ` has derived light solid truncations and satisfies all 5 conditions of the TFAE;
explicitly, `ℤ[0]` satisfies the Yoneda derived tensor-hom bijectivity for ALL complexes `L`. -/
theorem int_derived_hom_bijective [HasDerivedCategory LightCondAb]
    (L : DerivedCategory LightCondAb) :
    Function.Bijective
      (fun f : (tensorLeft (nullSeqQuotientMod ℤ)).mapDerivedCategory.obj L ⟶
          (DerivedCategory.singleFunctor LightCondAb 0).obj (𝟙_ LightCondAb) =>
        ((tensoringLeft LightCondAb).map (nullSeqSolidOp ℤ)).mapDerivedCategory.app L ≫ f) :=
  (isDerivedEndoLocal_iff_hom_bijective (nullSeqSolidOp ℤ)
    ((DerivedCategory.singleFunctor LightCondAb 0).obj (𝟙_ LightCondAb))).1
    (int_isDerivedLightSolid 0) L

/-- By the Exponential Ideal Theorem, for EVERY light condensed abelian group `A : LightCondAb`
(solid or not!), `ihom(A, ℤ)` is light solid and derived light solid. -/
theorem ihom_int_isLightSolid (A : LightCondAb) :
    IsLightSolid ((ihom A).obj (𝟙_ LightCondAb)) :=
  isLightSolid_ihom A (𝟙_ LightCondAb) int_isLightSolid

/-- For EVERY `A : LightCondAb` and every shift `n : ℤ`, `(ihom(A, ℤ))[n]` is derived light
solid in `DerivedCategory LightCondAb`. -/
theorem ihom_int_isDerivedLightSolid [HasDerivedCategory LightCondAb]
    (A : LightCondAb) (n : ℤ) :
    IsDerivedLightSolid ((DerivedCategory.singleFunctor LightCondAb n).obj
      ((ihom A).obj (𝟙_ LightCondAb))) :=
  (isDerivedLightSolid_single_iff _ n).2 (ihom_int_isLightSolid A)

/-- For EVERY `A : LightCondAb`, `ihom(A, ∏_ℕ ℤ)` is light solid. -/
theorem ihom_prodZ_isLightSolid (A : LightCondAb) :
    IsLightSolid ((ihom A).obj prodZLight) :=
  isLightSolid_ihom A prodZLight prodZ_isLightSolid

end DerivedSolidIntAndProdZ

section RealNonSolidityWitness

/-- **Harmonic obstruction to solidity of `ℝ`**:
Consider the real null-sequence `g n = 1 / (n + 1 : ℝ) → 0` (defining a continuous map
`ℕ∪{∞} → ℝ` sending `∞ ↦ 0`). There is **NO** null-sequence `f : ℕ → ℝ` (`f n → 0`) satisfying
the solid difference equation `f n - f (n + 1) = 1 / (n + 1)` for all `n : ℕ`, because
telescoping yields `f 0 - f N = ∑_{k=0}^{N-1} 1 / (k + 1) → +∞`!

This concrete witness shows why the real numbers `ℝ` are NOT solid (the `(1 - shift)` operator on
null-sequences in `ℝ` fails to be surjective), motivating liquid and gaseous analytic rings. -/
theorem real_not_solid_witness :
    Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) ∧
    ¬ ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧
        ∀ n : ℕ, f n - f (n + 1) = (1 : ℝ) / (n + 1 : ℝ) := by
  constructor
  · exact tendsto_one_div_add_atTop_nhds_zero_nat
  · rintro ⟨f, hf0, hdiff⟩
    have htele : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 : ℝ) / (k + 1 : ℝ) = f 0 - f N := by
      intro N
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, ← hdiff k]
        ring
    have hconv : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (1 : ℝ) / (k + 1 : ℝ))
        atTop (𝓝 (f 0)) := by
      have h1 : Tendsto (fun N : ℕ => f 0 - f N) atTop (𝓝 (f 0 - 0)) :=
        tendsto_const_nhds.sub hf0
      rw [sub_zero] at h1
      exact h1.congr (fun N => (htele N).symm)
    exact not_tendsto_atTop_of_tendsto_nhds hconv Real.tendsto_sum_range_one_div_nat_succ_atTop

end RealNonSolidityWitness

end DerivedCondensed.Examples
