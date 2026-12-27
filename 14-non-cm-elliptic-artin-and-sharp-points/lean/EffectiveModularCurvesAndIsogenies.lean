module
public import EffectiveModularCurvesAndIsogenies.ModularDessin
public import EffectiveModularCurvesAndIsogenies.GonalityThresholds
public import EffectiveModularCurvesAndIsogenies.SpecialPeriods
public import EffectiveModularCurvesAndIsogenies.ExplicitClassBounds
public import EffectiveModularCurvesAndIsogenies.RationalIsogenyWitness
public import EffectiveModularCurvesAndIsogenies.ReductionTests
public import EffectiveModularCurvesAndIsogenies.UniformityInputs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies

/-- No genus or cell-count assumptions: compute the Euler genus on the cosets. -/
theorem genus_by_cells (n : ℕ) [NeZero n] :
    (dessinGenus n : ℚ) = 1 + (CongruenceSubgroup.Gamma0 n).index / (12:ℚ)
      - (nuTwo n : ℚ)/4 - (nuThree n : ℚ)/3 - (cusp n : ℚ)/2 ∧
    (dessinGenus n = 0 ↔ n ∈ genusZero) ∧
    (dessinGenus n = 1 ↔ n ∈ genusOne) ∧ (dessinGenus n = 2 ↔ n ∈ genusTwo) := by
  refine ⟨dessin_shimura n,?_⟩
  rw [dessin_genus_eq]
  exact genus_classification n (Nat.pos_of_ne_zero (NeZero.ne n))

#print axioms genus_by_cells
end EffectiveModularCurvesAndIsogenies
