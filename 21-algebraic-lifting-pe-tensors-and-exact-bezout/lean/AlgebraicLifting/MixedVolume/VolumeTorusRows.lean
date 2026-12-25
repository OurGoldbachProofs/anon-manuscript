import AlgebraicLifting.MixedVolume.VolumeTorusShift
import AlgebraicLifting.MixedVolume.VolumeTorusSpectrum

/-! # Sparse rows in logarithmic coordinates

Finite lists may repeat exponents or contain zero coefficients. The
support check discards the latter, and the logarithmic derivatives
keep track of the exponents in the coefficient field.
-/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open AlgebraicLifting.Core MvPolynomial
open Finset
variable {ι K T : Type} [Field K] [Fintype ι] [Fintype T]

def sparseRow (v : T → ι →₀ ℕ) (c : T → K) : MvPolynomial ι K :=
  ∑ t, monomial (v t) (c t)

omit [Fintype ι] in
theorem sparseRow_mem (v : T → ι →₀ ℕ) (c : T → K) (Q : Set (ι → ℝ))
    (h : ∀ t, c t ≠ 0 → embed (v t) ∈ Q) : sparseRow v c ∈ slice K Q := by
  apply Submodule.sum_mem
  intro t _
  apply (monomial_mem_restrictSupport K).mpr
  exact or_iff_not_imp_right.mpr (h t)

theorem eval_torus_monomial (v : ι →₀ ℕ) (c : K) (y : ι → Kˣ) :
    eval (fun j => (y j : K)) (monomial v c) = c * characterValue v y := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  rfl

theorem eval_sparseRow (v : T → ι →₀ ℕ) (c : T → K) (y : ι → Kˣ) :
    eval (fun j => (y j : K)) (sparseRow v c) = ∑ t, c t * characterValue (v t) y := by
  simp only [sparseRow, map_sum, eval_torus_monomial]

theorem log_sparseRow (v : T → ι →₀ ℕ) (c : T → K) (y : ι → Kˣ) (j : ι) :
    eval (fun k => (y k : K)) (pderiv j (sparseRow v c)) * (y j : K) =
      ∑ t, c t * characterValue (v t) y * (v t j : K) := by
  let y' := fun k => (y k : K)
  rw [← show eval y' (X j) = (y j : K) from eval_X j, ← map_mul]
  simp only [sparseRow, map_sum, sum_mul, logDerivative, eval_torus_monomial]
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

variable [DecidableEq ι]

theorem sparseRow_jacobian (v : ι → T → ι →₀ ℕ) (c : ι → T → K) (y : ι → Kˣ) :
    (Matrix.of fun i j => eval (fun k => (y k : K)) (pderiv j (sparseRow (v i) (c i)))) *
      Matrix.diagonal (fun k => (y k : K)) =
      Matrix.of fun i j => ∑ t, c i t * characterValue (v i t) y * (v i t j : K) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.of_apply, Matrix.of_apply, log_sparseRow]

omit [DecidableEq ι] in
theorem sparseRow_pullback [Fintype K]
    (U : ι → ι → ℕ) (e : T → ι → ℕ) (s : ι → ℕ) (v : T → ι →₀ ℕ) (c : T → K)
    (he : ∀ t k, (∑ j, U j k * e t j) ≡ s k + v t k [MOD Fintype.card K - 1])
    (z y : ι → Kˣ) :
    (∑ t, c t * characterValue (e t) (z * pullPower U y)) =
      characterValue s y * eval (fun k => (y k : K))
        (sparseRow v (fun t => c t * characterValue (e t) z)) := by
  rw [eval_sparseRow, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [pullCharacter U (e t) s (v t) z y (he t)]
  ring

theorem sparseRow_nonsingular (v : ι → T → ι →₀ ℕ) (c : ι → T → K) (y : ι → Kˣ)
    (h : (Matrix.of fun i j => ∑ t, c i t * characterValue (v i t) y * (v i t j : K)).det ≠ 0) :
    (Matrix.of fun i j => eval (fun k => (y k : K)) (pderiv j (sparseRow (v i) (c i)))).det ≠ 0 := by
  rw [← sparseRow_jacobian, Matrix.det_mul] at h
  exact left_ne_zero_of_mul h

end AlgebraicLifting.MixedVolume
