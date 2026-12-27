import LogRankSignedRectangleAndTensorSystems.LrsCBalance
import LogRankSignedRectangleAndTensorSystems.LrsCAmplification

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem balancedMassStep (M P N : Matrix X Y ℝ) {c : ℝ}
    (hc : |c| = 1) (hp : ∀ x y, 0 ≤ P x y) (hn : ∀ x y, 0 ≤ N x y)
    (sp : ∀ x y, P x y * (1 - 2 * M x y) = c * P x y)
    (sn : ∀ x y, N x y * (1 - 2 * M x y) = -c * N x y)
    (R : Set X × Set Y) (hP : 0 < rectMass P R) (hN : 0 < rectMass N R) :
    ∃ T, 2 * disc M ≤ 3 * (rectMass P T / rectMass P R - rectMass N T / rectMass N R) := by
  let A := restrictedWeight P R
  let B := restrictedWeight N R
  let u := (rectMass P R)⁻¹
  let v := (rectMass N R)⁻¹
  let μ : Matrix X Y ℝ := Matrix.of fun x y => (1/2) * (u * A x y + v * B x y)
  let W : Matrix X Y ℝ := Matrix.of fun x y => (1/2) * (u * A x y - v * B x y)
  have hA : u * (∑ x, ∑ y, A x y) = 1 := inv_mul_cancel₀ hP.ne'
  have hB : v * (∑ x, ∑ y, B x y) = 1 := inv_mul_cancel₀ hN.ne'
  have hμ : TableLaw μ := by
    constructor
    · intro x y
      have ha := restrictedWeight_nonneg hp R x y
      have hb := restrictedWeight_nonneg hn R x y
      exact mul_nonneg (show 0 ≤ (1/2:ℝ) by norm_num)
        (add_nonneg (mul_nonneg (inv_nonneg.mpr hP.le) ha)
          (mul_nonneg (inv_nonneg.mpr hN.le) hb))
    · simp only [μ, Matrix.of_apply, ← Finset.mul_sum, Finset.sum_add_distrib]
      linarith only [hA, hB]
  have hW : (∑ x, ∑ y, W x y) = 0 := by
    simp only [W, Matrix.of_apply, ← Finset.mul_sum, Finset.sum_sub_distrib]
    linarith only [hA, hB]
  have hd : disc M ≤ rectangleNorm W := by
    obtain ⟨a, b, e⟩ := rectangleNorm_attained (weightedSign μ M)
    have eq : entryPair (weightedSign μ M) (tile a b) = c * entryPair W (tile a b) := by
      unfold entryPair
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have h₁ : A x y * (1 - 2 * M x y) = c * A x y := by
        unfold A restrictedWeight
        rw [Matrix.of_apply, mul_right_comm, sp, mul_assoc]
      have h₂ : B x y * (1 - 2 * M x y) = -c * B x y := by
        unfold B restrictedWeight
        rw [Matrix.of_apply, mul_right_comm, sn, mul_assoc]
      simp only [weightedSign, μ, W, Matrix.of_apply]
      rw [mul_assoc (1/2 : ℝ) _ (1 - 2 * M x y), add_mul, mul_assoc u, mul_assoc v, h₁, h₂]
      ring
    have h := disc_le_of_law M hμ
    rw [e, eq, abs_mul, hc, one_mul] at h
    exact h.trans (rectangleNorm_ge _ _ _)
  obtain ⟨T, hT⟩ := balancedCut hW
  have et : 2 * rectMass W T = rectMass P (R ⊓ T) / rectMass P R -
      rectMass N (R ⊓ T) / rectMass N R := by
    rw [← restrictionIntersection, ← restrictionIntersection]
    change 2 * rectMass W T = rectMass A T / rectMass P R - rectMass B T / rectMass N R
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm _ u, mul_comm _ v]
    unfold rectMass entryPair
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [W, Matrix.of_apply]
    ring
  exact ⟨R ⊓ T, by linarith only [hd, hT, et]⟩

-- P and N are the positive and negative parts of the input law after choosing
-- a majority sign. The conclusion keeps a fraction at least η^m/m of P.
theorem lovettAmplification (M P N : Matrix X Y ℝ) {c : ℝ}
    (hc : |c| = 1) (hp : ∀ x y, 0 ≤ P x y) (hn : ∀ x y, 0 ≤ N x y)
    (sp : ∀ x y, P x y * (1 - 2 * M x y) = c * P x y)
    (sn : ∀ x y, N x y * (1 - 2 * M x y) = -c * N x y)
    (hP : 0 < ∑ x, ∑ y, P x y) (hs : (∑ x, ∑ y, N x y) ≤ ∑ x, ∑ y, P x y)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) {m : ℕ} (hm : 1 ≤ (m : ℝ))
    (hd : 3 ≤ 2 * m * disc M) :
    ∃ R, 0 < rectMass P R ∧ η ^ m * (∑ x, ∑ y, P x y) ≤ m * rectMass P R ∧
      rectMass N R ≤ η * rectMass P R := by
  classical
  rw [← rectMass_univ] at hP
  rw [← rectMass_univ, ← rectMass_univ] at hs
  rw [← rectMass_univ]
  refine finiteAmplification (rectMass P) (rectMass N) _ hP (rectMass_nonneg hn) hs hη hη' hm ?_
  intro R ha hb
  obtain ⟨T, ht⟩ := balancedMassStep M P N hc hp hn sp sn R ha hb
  exact ⟨T, by linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) m), hd]⟩

theorem amplificationReceipt (M μ P N : Matrix X Y ℝ) {c : ℝ} (hμ : TableLaw μ)
    (hc : |c| = 1) (hp : ∀ x y, 0 ≤ P x y) (hn : ∀ x y, 0 ≤ N x y)
    (hsum : ∀ x y, P x y + N x y = μ x y)
    (sp : ∀ x y, P x y * (1 - 2 * M x y) = c * P x y)
    (sn : ∀ x y, N x y * (1 - 2 * M x y) = -c * N x y)
    (hs : (∑ x, ∑ y, N x y) ≤ ∑ x, ∑ y, P x y)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) {m : ℕ} (hm : 1 ≤ (m : ℝ))
    (hd : 3 ≤ 2 * m * disc M) :
    ∃ R, η ^ m ≤ 2 * m * rectMass μ R ∧
      (1 - η) * rectMass μ R ≤ (1 + η) * |rectMass (weightedSign μ M) R| := by
  have h₀ : (∑ x, ∑ y, P x y) + (∑ x, ∑ y, N x y) = 1 := by
    simp only [← Finset.sum_add_distrib, hsum]
    exact hμ.2
  have h₁ : 1 ≤ 2 * (∑ x, ∑ y, P x y) := by linarith only [hs, h₀]
  obtain ⟨R, _, hR, hRN⟩ := lovettAmplification M P N hc hp hn sp sn
    (by linarith only [h₁]) hs hη hη' hm hd
  have em : rectMass μ R = rectMass P R + rectMass N R := by
    unfold rectMass entryPair
    simp only [← Finset.sum_add_distrib, ← add_mul, hsum]
  have ew : rectMass (weightedSign μ M) R = c * (rectMass P R - rectMass N R) := by
    unfold rectMass entryPair
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [weightedSign, Matrix.of_apply, ← hsum, add_mul, sp, sn]
    ring
  refine ⟨R, ?_, ?_⟩
  · rw [em]
    linarith only [mul_le_mul_of_nonneg_left h₁ (pow_nonneg hη.le m), hR,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (rectMass_nonneg hn R)]
  · rw [em, ew, abs_mul, hc, one_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
    linarith only [hRN]

-- Arbitrary input law. The absolute bias permits both majority signs.
theorem lovettBiasedRectangle {M μ : Matrix X Y ℝ} (hM : Binary M) (hμ : TableLaw μ)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) {m : ℕ} (hm : 1 ≤ (m : ℝ))
    (hd : 3 ≤ 2 * m * disc M) :
    ∃ R, η ^ m ≤ 2 * m * rectMass μ R ∧
      (1 - η) * rectMass μ R ≤ (1 + η) * |rectMass (weightedSign μ M) R| := by
  let P : Matrix X Y ℝ := Matrix.of fun i j => μ i j * (1 - M i j)
  let N : Matrix X Y ℝ := Matrix.of fun i j => μ i j * M i j
  have hp : ∀ i j, 0 ≤ P i j := by
    intro i j
    rcases hM i j with e | e <;> simp [P, e, hμ.1 i j]
  have hn : ∀ i j, 0 ≤ N i j := by
    intro i j
    rcases hM i j with e | e <;> simp [N, e, hμ.1 i j]
  have he : ∀ i j, P i j + N i j = μ i j := by
    intro i j
    simp only [P, N, Matrix.of_apply]
    ring
  have sp : ∀ i j, P i j * (1 - 2 * M i j) = 1 * P i j := by
    intro i j
    rcases hM i j with e | e <;> simp [P, e]
  have sn : ∀ i j, N i j * (1 - 2 * M i j) = -1 * N i j := by
    intro i j
    rcases hM i j with e | e <;> simp only [N, Matrix.of_apply, e] <;> ring
  rcases le_total (∑ i, ∑ j, N i j) (∑ i, ∑ j, P i j) with h|h
  · exact amplificationReceipt M μ P N hμ (c := 1) abs_one hp hn he sp sn h hη hη' hm hd
  · exact amplificationReceipt M μ N P hμ (c := -1) (by norm_num) hn hp
      (fun i j => (add_comm _ _).trans (he i j)) sn (by rw [neg_neg]; exact sp) h hη hη' hm hd

end LogRankSignedRectangleAndTensorSystems
