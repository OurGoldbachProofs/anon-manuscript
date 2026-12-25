module

public import GRHApplications.Comparison
public import GRHApplications.Global

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications
noncomputable section
open GRHPillars Finset

open scoped Classical

/-- A mean-square bound for the error in the binary generating function. -/
theorem discrepancy_integral (hg : PrimitiveGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
      (∫ x in (0:ℝ)..1, ‖discrepancy N x‖^2) ≤
        C * Real.sqrt N * Real.log (3 * (N:ℝ))^5 * ((N:ℝ) / 2)^2 := by
  obtain ⟨D,hD,h⟩ := pointwise_comparison hg
  refine ⟨384 * D, by positivity, ?_⟩
  intro N hN
  let L := Real.log (3 * (N:ℝ))
  have hL : 1 ≤ L := log_scale (by omega)
  have hs : (Nat.sqrt N : ℝ)^3 ≤ Real.sqrt N * N := by
    have ht : (Nat.sqrt N : ℝ)^2 ≤ N := by exact_mod_cast Nat.le_sqrt'.mp le_rfl
    rw [show (Nat.sqrt N : ℝ)^3 = Nat.sqrt N * (Nat.sqrt N : ℝ)^2 by ring]
    exact mul_le_mul ((Real.le_sqrt (by positivity) (by positivity)).mpr ht) ht
      (sq_nonneg _) (Real.sqrt_nonneg _)
  let A := D * (Nat.sqrt N : ℝ)^3 * L^4
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    _ ≤ ∫ x in (0:ℝ)..1, A * totalMass N x := by
      exact intervalIntegral.integral_mono_on zero_le_one
        (((discrepancy_cont N).norm.pow 2).intervalIntegrable _ _)
        (((total_cont N).const_mul A).intervalIntegrable _ _) (fun x _ => h N hN x)
    _ ≤ A * (96 * N * L) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (total_mass hN) hA
    _ ≤ D * (Real.sqrt N * N) * L^4 * (96 * N * L) := by
      unfold A
      gcongr
    _ = _ := by unfold L; ring

/-- Bessel and the positive main coefficient give the dyadic bound. -/
theorem proved_blocks (hg : PrimitiveGRH) : BlockEstimate := by
  obtain ⟨N₀,h⟩ := exception_bessel
  obtain ⟨C,hC,hi⟩ := discrepancy_integral hg
  refine ⟨C,hC,max N₀ 16,?_⟩
  intro N hN
  obtain ⟨hl, hu⟩ := max_le_iff.mp hN
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact le_of_mul_le_mul_right ((h N hl).trans (hi N hu)) (by positivity)

/-- Binary Goldbach exceptional set under primitive Dirichlet GRH. -/
theorem binary_goldbach_exceptional_grh (hg : PrimitiveGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 8 ≤ X →
      (((Icc 4 X).filter (fun N => Even N ∧
        ¬ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ N = p₁ + p₂)).card : ℝ) ≤
        C * Real.sqrt X * Real.log (3 * (X:ℝ))^5 :=
  binary_global (proved_blocks hg)

theorem binary_goldbach_exceptional_grh_twelve (hg : PrimitiveGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 8 ≤ X →
      (((Icc 4 X).filter (fun N => Even N ∧
        ¬ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ N = p₁ + p₂)).card : ℝ) ≤
        C * Real.sqrt X * Real.log (3 * (X:ℝ))^12 := by
  obtain ⟨C,hC,h⟩ := binary_goldbach_exceptional_grh hg
  refine ⟨C,hC,fun X hx => (h X hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (log_scale (by omega)) (by decide))
    (by positivity)

end
end GRHApplications
