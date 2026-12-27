import LogRankSignedRectangleAndTensorSystems.LrsCDiscrepancy
import LogRankSignedRectangleAndTensorSystems.LrsCSudakov

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type}

noncomputable def restrictedWeight (P : Matrix X Y ℝ) (R : Set X × Set Y) : Matrix X Y ℝ :=
  Matrix.of fun x y => P x y * tile R.1 R.2 x y

theorem restrictedWeight_nonneg {P : Matrix X Y ℝ} (h : ∀ x y, 0 ≤ P x y)
    (R : Set X × Set Y) (x : X) (y : Y) : 0 ≤ restrictedWeight P R x y := by
  classical
  by_cases hx : x ∈ R.1 <;> by_cases hy : y ∈ R.2 <;>
    simp [restrictedWeight, tile_apply, bit, Set.indicator_apply, hx, hy, h x y]

variable [Fintype X] [Fintype Y]

noncomputable def rectMass (P : Matrix X Y ℝ) (R : Set X × Set Y) : ℝ :=
  entryPair P (tile R.1 R.2)

theorem rectMass_univ (P : Matrix X Y ℝ) :
    rectMass P (Set.univ, Set.univ) = ∑ x, ∑ y, P x y := by
  unfold rectMass entryPair
  simp only [tile_apply, bit_of_mem (Set.mem_univ _), mul_one]

theorem rectMass_nonneg {P : Matrix X Y ℝ} (h : ∀ x y, 0 ≤ P x y) (R : Set X × Set Y) :
    0 ≤ rectMass P R := by
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (h x y) ?_
  rw [tile_apply]
  have hb {I : Type} (A : Set I) (i : I) : 0 ≤ bit A i := by
    by_cases hi : i ∈ A
    · rw [bit_of_mem hi]; exact zero_le_one
    · rw [bit_of_notMem hi]
  exact mul_nonneg (hb _ _) (hb _ _)

theorem balancedCut {W : Matrix X Y ℝ} (h : (∑ x, ∑ y, W x y) = 0) :
    ∃ R : Set X × Set Y, rectangleNorm W ≤ 3 * rectMass W R := by
  obtain ⟨a, b, he⟩ := rectangleNorm_attained W
  have split : rectMass W (a, b) + rectMass W (aᶜ, b) + rectMass W (a, bᶜ) +
      rectMass W (aᶜ, bᶜ) = 0 := by
    rw [← h]
    unfold rectMass entryPair
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    classical
    by_cases hx : x ∈ a <;> by_cases hy : y ∈ b <;>
      simp [tile_apply, bit, hx, hy]
  have hδ : rectangleNorm W ≤ |-rectMass W (a, b)| := by
    rw [abs_neg, he]
    exact le_rfl
  have ht := complementaryDeficit (b := -rectMass W (aᶜ, b)) (c := -rectMass W (a, bᶜ))
    (d := -rectMass W (aᶜ, bᶜ)) (by linarith only [split]) (by rw [he]; exact abs_nonneg _) hδ
  rcases ht with q|q|q|q
  · exact ⟨(a, b), by linarith only [q]⟩
  · exact ⟨(aᶜ, b), by linarith only [q]⟩
  · exact ⟨(a, bᶜ), by linarith only [q]⟩
  · exact ⟨(aᶜ, bᶜ), by linarith only [q]⟩

theorem restrictionIntersection (P : Matrix X Y ℝ) (R T : Set X × Set Y) :
    rectMass (restrictedWeight P R) T = rectMass P (R ⊓ T) := by
  classical
  unfold rectMass entryPair
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  change P x y * tile R.1 R.2 x y * tile T.1 T.2 x y = P x y * tile (R.1 ∩ T.1) (R.2 ∩ T.2) x y
  simp only [tile_apply, bit, Set.indicator_apply, Set.mem_inter_iff]
  split_ifs <;> simp_all

end LogRankSignedRectangleAndTensorSystems
