import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TwistedFamily
open scoped ComplexConjugate

/-- Orthogonality for a family of phases indexed by distinct short products. -/
theorem orthogonalEnergy {ι κ : Type} [DecidableEq ι]
    (s : Finset ι) (t : Finset κ) (a : ι → ℂ) (χ : κ → ι → ℂ) (D : ℂ)
    (ho : ∀ i ∈ s, ∀ j ∈ s,
      ∑ k ∈ t, χ k i * conj (χ k j) = if i=j then D else 0) :
    ∑ k ∈ t, (∑ i ∈ s, a i * χ k i) * conj (∑ i ∈ s, a i * χ k i) =
      D * ∑ i ∈ s, a i * conj (a i) := by
  calc
    _ = ∑ k ∈ t, ∑ i ∈ s, ∑ j ∈ s,
        (a i * conj (a j)) * (χ k i * conj (χ k j)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      ring
    _ = ∑ i ∈ s, ∑ j ∈ s,
        (a i * conj (a j)) * ∑ k ∈ t, χ k i * conj (χ k j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_congr rfl (fun j hj => congrArg (a i * conj (a j) * ·) (ho i hi j hj))]
      simp [hi, mul_comm]

theorem shortProducts {ι : Type} (s : Finset ι) (a b : ι → ℂ) (B C : ℝ)
    (hb : ∀ i ∈ s, ‖b i‖^2 ≤ B) (hn : 0 ≤ B)
    (ha : ∑ i ∈ s, ‖a i‖^2 ≤ C) :
    ∑ i ∈ s, ‖a i * b i‖^2 ≤ C*B := by
  calc
    _ ≤ ∑ i ∈ s, ‖a i‖^2*B := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_left (hb i hi) (sq_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right ha hn

theorem nearPrincipal (S M x η : ℝ) (hs : η*x/4 ≤ S)
    (hm : M ≤ η*x/8) : η*x/8 ≤ S-M := by linarith

/-- Summing diagonal matrix elements in the original coordinate order. -/
theorem evaluationSum {ι κ : Type}
    (x : Finset ι) (e : Finset κ) (a : ι → ℝ) (u : ι → κ → ℂ)
    (C : ℝ) (hu : ∀ i ∈ x, ∑ j ∈ e, ‖u i j‖^2 ≤ C) :
    ∑ j ∈ e, ∑ i ∈ x, (a i)^2 * ‖u i j‖^2 ≤ C * ∑ i ∈ x, (a i)^2 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.mul_sum, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hu i hi) (sq_nonneg _)

end TwistedFamily

#print axioms TwistedFamily.orthogonalEnergy
#print axioms TwistedFamily.shortProducts
#print axioms TwistedFamily.nearPrincipal
#print axioms TwistedFamily.evaluationSum
