import LogRankSignedRectangleAndTensorSystems.LrsBase
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

-- Song–Zhang (20). Its symmetry is the reason the commutator can be estimated.
noncomputable def testPolynomial (p s t : ℝ) : ℝ :=
  3 * s * t - s ^ 2 * t - s * t ^ 2 + p * (s - t) ^ 2

theorem testPolynomial_symm (p s t : ℝ) :
    testPolynomial p s t = testPolynomial p t s := by
  unfold testPolynomial
  ring

theorem testPolynomial_binary (p s : ℝ) {t : ℝ} (h : t = 0 ∨ t = 1) :
    testPolynomial p s t = t + (p - t) * (s - t) ^ 2 := by
  unfold testPolynomial
  rcases h with e | e <;> rw [e] <;> ring

theorem binaryTestSymmetry {J : Type} [Fintype J] (p s t c : J → ℝ)
    (hs : ∀ j, s j = 0 ∨ s j = 1) (ht : ∀ j, t j = 0 ∨ t j = 1) :
    (∑ j, c j * t j) + (∑ j, c j * ((p j - t j) * (s j - t j) ^ 2)) =
    (∑ j, c j * s j) + (∑ j, c j * ((p j - s j) * (t j - s j) ^ 2)) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_add, ← mul_add, ← testPolynomial_binary _ _ (ht j),
    ← testPolynomial_binary _ _ (hs j), testPolynomial_symm]

-- Entrywise form of (21) in the eigenbasis of the positive root.
-- When both eigenvalues vanish, the left side is zero without cancellation.
theorem commutatorEntry {x y a b f : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : (x ^ 2 - y ^ 2) * f = y * b - x * a) :
    ((x - y) * f) ^ 2 ≤ b ^ 2 + a ^ 2 := by
  rcases (add_nonneg hx hy).eq_or_lt with hz | hz
  · rw [show x - y = 0 by linarith only [hz, hx, hy], zero_mul, sq, mul_zero]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have he' : (x + y) * ((x - y) * f) = y * b - x * a := by
    linarith only [he]
  apply le_of_mul_le_mul_left _ (pow_pos hz 2)
  rw [← mul_pow, he']
  linarith only [sq_nonneg (x * b + y * a),
    mul_nonneg (mul_nonneg hx hy) (add_nonneg (sq_nonneg a) (sq_nonneg b))]

theorem commutatorHS {I : Type} [Fintype I] (σ : I → ℝ) (F E : Matrix I I ℝ)
    (hp : ∀ i, 0 ≤ σ i)
    (he : ∀ i j, (σ i ^ 2 - σ j ^ 2) * F i j = σ j * E j i - σ i * E i j) :
    (∑ i, ∑ j, ((σ i - σ j) * F i j) ^ 2) ≤ 2 * ∑ i, ∑ j, E i j ^ 2 := by
  calc
    _ ≤ ∑ i, ∑ j, (E j i ^ 2 + E i j ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        commutatorEntry (hp i) (hp j) (he i j)
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm, two_mul]

end LogRankSignedRectangleAndTensorSystems
