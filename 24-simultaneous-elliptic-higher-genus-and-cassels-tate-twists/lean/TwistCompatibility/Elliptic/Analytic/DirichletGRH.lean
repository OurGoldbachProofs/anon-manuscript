import Mathlib

noncomputable section
namespace TwistCompatibility.Elliptic.Analytic
open Finset
open scoped Classical

/-- Prime indices in the real half-open interval. -/
def window (X : ℝ) : Finset ℕ := (Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime

theorem mem_window {q : ℕ} {X : ℝ} (hx : 0 ≤ X) :
    q ∈ window X ↔ Nat.Prime q ∧ X < (q : ℝ) ∧ (q : ℝ) ≤ 2 * X := by
  rw [window, mem_filter, mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (by positivity),
    and_comm]

def logWeight (X : ℝ) (P : ℕ → Prop) : ℝ :=
  ∑ q ∈ window X, if P q then Real.log q else 0

def testSum (X : ℝ) (f : ℕ → ℂ) : ℂ := ∑ q ∈ window X, f q * Real.log q

def scale (N : ℕ) (X : ℝ) : ℝ := Real.sqrt X * Real.log (2 * N * X) ^ 2

theorem scale_nonneg (N : ℕ) (X : ℝ) : 0 ≤ scale N X := by
  unfold scale
  positivity

/-- One estimate on prime sums, including imprimitive characters and the principal term.
The constant is uniform in the modulus, character and window. -/
def DirichletCharSumGRH (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (χ : DirichletCharacter ℂ n) (X : ℝ), 2 ≤ X →
    ‖testSum X (fun q => χ q) - (if χ = 1 then (X : ℂ) else 0)‖ ≤ C * scale n X

/-- Weighted comparison with the sum on all prime powers. -/
theorem remove_powers {X : ℝ} (hx : 2 ≤ X) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖(∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, f n * ArithmeticFunction.vonMangoldt n) -
      testSum X f‖ ≤ 2 * Real.sqrt (2 * X) * Real.log (2 * X) := by
  let I := Ioc ⌊X⌋₊ ⌊2 * X⌋₊
  let g := fun n : ℕ => f n * ArithmeticFunction.vonMangoldt n
  have he : testSum X f = ∑ n ∈ I with Nat.Prime n, g n := by
    apply sum_congr rfl
    intro n hn
    dsimp only [g]
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hn).2]
  change ‖(∑ n ∈ I, g n) - testSum X f‖ ≤ _
  rw [he, ← sum_filter_add_sum_filter_not I Nat.Prime g, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (Chebyshev.psi_sub_theta_le (x := 2 * X) (by linarith))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  apply le_trans (b := ∑ n ∈ I with ¬Nat.Prime n, ArithmeticFunction.vonMangoldt n)
  · apply sum_le_sum
    intro n _
    dsimp only [g]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (hf n)
  · apply sum_le_sum_of_subset_of_nonneg
    · exact filter_subset_filter _ (Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
    exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

end TwistCompatibility.Elliptic.Analytic
