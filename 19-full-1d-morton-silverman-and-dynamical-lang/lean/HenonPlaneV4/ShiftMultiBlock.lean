import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace ProjectedDigitColumns
open Module

/-- V is the product of the unit components, U the image of the
interior columns. Each fixed word on the boundary acts by a linear map. -/
theorem projectedRank {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {b : ℕ} (U : Submodule K V)
    (A : Fin b → V →ₗ[K] V) (h : ∀ y, ∃ u : Fin b → U, (∑ i, A i (u i)) = y) :
    finrank K V ≤ b * finrank K U := by
  let T : (Fin b → U) →ₗ[K] V :=
    ∑ i, ((A i).comp U.subtype).comp (LinearMap.proj i)
  have hs : Function.Surjective T := by
    intro y
    obtain ⟨u,hu⟩ := h y
    refine ⟨u,?_⟩
    simpa only [T, LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
      Submodule.subtype_apply] using hu
  have hr := LinearMap.finrank_le_finrank_of_surjective hs
  rw [finrank_pi_fintype] at hr
  simpa using hr

theorem unitRank {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U : Submodule K V) (g : V ≃ₗ[K] V) :
    finrank K (LinearMap.range (g.toLinearMap.comp U.subtype)) = finrank K U :=
  LinearMap.finrank_range_of_inj (g.injective.comp U.subtype_injective)

theorem sparseDeterminant {N C n p R S K : ℕ} (rank : S ≤ K*R)
    (lower : C * n^3 * N * K < p * S) (upper : p * R ≤ C * n^3 * N) : False := by
  have h := (Nat.mul_le_mul_left p rank)
  rw [Nat.mul_comm K R, ← Nat.mul_assoc] at h
  exact lower.not_ge (h.trans (Nat.mul_le_mul_right _ upper))

theorem threeStepGain (d : ℕ) (hd : 2 ≤ d) : 1 < d*(d-1)^2 := by
  have h := Nat.pow_le_pow_left (by omega : 1 ≤ d-1) 2
  exact lt_of_lt_of_le (by omega : 1 < d*1^2) (Nat.mul_le_mul_left _ h)

theorem fourDimGain (d : ℕ) (hd : 3 ≤ d) : d < (d-1)^3 := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hd
  rw [ha, show 3+a-1 = 2+a by omega]
  have h : (2+a)^3 = 8+12*a+6*a^2+a^3 := by ring
  omega

#print axioms projectedRank
#print axioms unitRank
#print axioms sparseDeterminant
#print axioms threeStepGain
#print axioms fourDimGain
end ProjectedDigitColumns
