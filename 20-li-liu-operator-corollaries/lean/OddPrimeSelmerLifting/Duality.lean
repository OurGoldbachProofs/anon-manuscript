import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting

open Matrix
variable {I J K : Type} [Field K] [Fintype I] [Fintype J]

def opposite (M : Matrix I J K) := -M.transpose

theorem paired_cancel (M : Matrix I J K) (x : I → K) (y : J → K) :
    dotProduct x (M.mulVec y) + dotProduct y ((opposite M).mulVec x) = 0 := by
  rw [opposite, neg_mulVec, dotProduct_neg, dotProduct_transpose_mulVec, add_neg_cancel]

theorem opposite_rank (M : Matrix I J K) : (opposite M).rank = M.rank := by
  have e : (opposite M).mulVecLin.range = M.transpose.mulVecLin.range := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨-x, by simp [opposite]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨-x, by simp [opposite]⟩
  rw [Matrix.rank, e]
  exact Matrix.rank_transpose M

/-- The two blocks are independent; no identification of the axes is needed. -/
theorem paired_tangent (M N : Matrix I J K) (x dx : I → K) (y dy : J → K) :
    (dotProduct dx (M.mulVec y) + dotProduct x (N.mulVec y) + dotProduct x (M.mulVec dy)) +
    (dotProduct dy ((opposite M).mulVec x) + dotProduct y ((opposite N).mulVec x) +
      dotProduct y ((opposite M).mulVec dx)) = 0 := by
  rw [show ∀ (A : Matrix I J K) (a : I → K) (b : J → K),
      dotProduct b ((opposite A).mulVec a) = -dotProduct a (A.mulVec b)
      from fun _ _ _ => eq_neg_of_add_eq_zero_right (paired_cancel _ _ _)]
  simp only [opposite, neg_mulVec, dotProduct_neg, dotProduct_transpose_mulVec]
  abel

variable {p : ℕ} [Fact (Nat.Prime p)]

omit [Fintype J] in
theorem frobenius_increment [CharP K p] (t dt x dx : I → K) (s : K) :
    (∑ i, (t i + s * dt i) * (x i + s * dx i)^p) =
    (∑ i, t i * x i^p) + s * (∑ i, dt i * x i^p) +
      s^p * (∑ i, (t i + s * dt i) * dx i^p) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_pow_char, mul_pow]
  ring

omit [Fintype J] in
theorem prime_linear (t x : I → ZMod p) :
    (∑ i, t i * x i^p) = dotProduct t x := by
  simp only [dotProduct, ZMod.pow_card]

omit [Fact (Nat.Prime p)] in
theorem dual_frobenius (M : Matrix I J K) (x : I → K) (y : J → K)
    (t : I → K) :
    dotProduct x (M.mulVec y) + (∑ i, t i * x i^p) +
      dotProduct y ((opposite M).mulVec x) = ∑ i, t i * x i^p := by
  rw [add_right_comm, paired_cancel, zero_add]

/-- Already in dimension one the proposed quadratic identity fails. -/
theorem square_obstruction (hp : 2 < p) :
    ∃ x : ZMod p, x ^ 2 ≠ x ^ p := by
  refine ⟨-1, ?_⟩
  rw [ZMod.pow_card, neg_sq, one_pow]
  have : Fact (2 < p) := ⟨hp⟩
  exact (ZMod.neg_one_ne_one (n := p)).symm

end OddPrimeSelmerLifting
