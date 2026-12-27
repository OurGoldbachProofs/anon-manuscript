import LogRankSignedRectangleAndTensorSystems.LrsCCommutator

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {I : Type} [Fintype I]

-- The channel uses entrywise squares, whereas the marginal test uses matrix multiplication.
theorem squareRootCoupling (R : Matrix I I ℝ) (μ : I → ℝ)
    (hs : ∀ i j, R i j = R j i) (hd : ∀ i, (R * R) i i = μ i) :
    (∀ i, ∑ j, R i j ^ 2 = μ i) ∧ (∀ j, ∑ i, R i j ^ 2 = μ j) := by
  constructor
  · intro i
    rw [← hd, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq, ← hs i j]
  · intro j
    rw [← hd, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq, ← hs i j]

theorem exceptionalChannelMass (R B C : Matrix I I ℝ) (hb : ∀ i j, B i j ^ 2 ≤ C i j) :
    (∑ i, ∑ j, if 4 * C i j < R i j ^ 2 then R i j ^ 2 else 0) ≤
      4 * ∑ i, ∑ j, (R i j - B i j) ^ 2 := by
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split
  · next h =>
      linarith only [h, hb i j, sq_nonneg (R i j - 2 * B i j)]
  · exact mul_nonneg (by norm_num) (sq_nonneg _)

theorem conditionalLeastSquares {π z : I → ℝ} (hπ : ∀ i, 0 ≤ π i) {m : ℝ}
    (hm : ∑ i, π i * (z i - m) = 0) (t : ℝ) :
    ∑ i, π i * (z i - m) ^ 2 ≤ ∑ i, π i * (z i - t) ^ 2 := by
  have e : (∑ i, π i * (z i - t) ^ 2) = (∑ i, π i * (z i - m) ^ 2) +
      (2 * (m - t)) * (∑ i, π i * (z i - m)) + (∑ i, π i * (m - t) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e, hm, mul_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_nonneg (hπ i) (sq_nonneg _))

-- The diagonal-coordinate squared error equals the commutator energy in the
-- spectral basis. Stating this equality explicitly isolates the change of basis.
theorem channelVariance (R F E : Matrix I I ℝ) (σ z m : I → ℝ)
    (hp : ∀ i, 0 ≤ σ i)
    (hm : ∀ j, ∑ i, R i j ^ 2 * (z i - m j) = 0)
    (he : ∀ i j, (σ i ^ 2 - σ j ^ 2) * F i j = σ j * E j i - σ i * E i j)
    (hc : (∑ j, ∑ i, R i j ^ 2 * (z i - z j) ^ 2) =
      ∑ i, ∑ j, ((σ i - σ j) * F i j) ^ 2)
    {L T : ℝ} (hb : (∑ i, ∑ j, E i j ^ 2) ≤ 2 * L ^ 2 * T) :
    (∑ j, ∑ i, R i j ^ 2 * (z i - m j) ^ 2) ≤ 4 * L ^ 2 * T := by
  calc
    _ ≤ ∑ j, ∑ i, R i j ^ 2 * (z i - z j) ^ 2 :=
      Finset.sum_le_sum fun j _ =>
        conditionalLeastSquares (fun i => sq_nonneg (R i j)) (hm j) (z j)
    _ = _ := hc
    _ ≤ 2 * ∑ i, ∑ j, E i j ^ 2 := commutatorHS σ F E hp he
    _ ≤ _ := by linarith only [hb]

end LogRankSignedRectangleAndTensorSystems
