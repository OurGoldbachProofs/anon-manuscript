import NoetherCalogeroMoserAndBrauerObstructions.NcmCCoeffRotation
import NoetherCalogeroMoserAndBrauerObstructions.NcmCCoeffDescent
import NoetherCalogeroMoserAndBrauerObstructions.NcmCTraceIsolation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

noncomputable section

open IntermediateField

variable (L : Type*) [Field L] [Algebra ℚ L]

theorem rationalRegular (x : RationalField ℚ 8) :
    rationalEmbedding L x ∈ regularField L 8 ↔ x ∈ regularField ℚ 8 := by
  rw [memRegular, memRegular, rotateEmbedding]
  exact (rationalEmbedding L).injective.eq_iff

variable [FiniteDimensional ℚ L] [IsGalois ℚ L]

/-- Coefficient extension commutes with taking cyclic invariants.
The proof recovers each invariant from scalar twists of its Galois trace. -/
theorem cyclicBaseChange (K : IntermediateField L (RationalField L 8))
    (hK : ∀ v ∈ regularField ℚ 8, rationalEmbedding L v ∈ K) :
    regularField L 8 ≤ K := by
  classical
  intro x hx
  have hfix := (memRegular _).mp hx
  let _ := Fintype.ofFinite (L ≃ₐ[ℚ] L)
  let g := fun σ => coeffAct L σ x
  have hg : g 1 = x := coeffAct_one L x
  rw [← hg]
  refine isolateTrace L K Finset.univ g (Finset.mem_univ _) ?_
  intro a
  let s := ∑ σ : L ≃ₐ[ℚ] L, coeffAct L σ (algebraMap L (RationalField L 8) a * x)
  have hs : s = ∑ σ : L ≃ₐ[ℚ] L, algebraMap L (RationalField L 8) (σ a) * g σ := by
    simp only [s, map_mul, coeffAct_scalar, g]
  rw [← hs]
  have hτ (τ : L ≃ₐ[ℚ] L) : coeffAct L τ s = s := by
    unfold s
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => (coeffAct_mul L τ σ _).symm
  have hσ : s ∈ regularField L 8 := by
    rw [memRegular]
    simp only [s, map_sum, rotateCoefficients, map_mul, AlgEquiv.commutes, hfix]
  obtain ⟨v,hv⟩ := rationalOfFixed L s hτ
  rw [← hv] at hσ ⊢
  exact hK v ((rationalRegular L v).mp hσ)

end

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
