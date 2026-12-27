import LogRankSignedRectangleAndTensorSystems.LrsCDual
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} [Fintype X] [Fintype Y]

def TableLaw (μ : Matrix X Y ℝ) : Prop :=
  (∀ x y, 0 ≤ μ x y) ∧ (∑ x, ∑ y, μ x y) = 1

noncomputable def weightedSign (μ M : Matrix X Y ℝ) : Matrix X Y ℝ :=
  Matrix.of fun x y => μ x y * (1 - 2 * M x y)

noncomputable def disc (M : Matrix X Y ℝ) : ℝ :=
  sInf {d : ℝ | ∃ μ, TableLaw μ ∧ d = rectangleNorm (weightedSign μ M)}

theorem uniformTableLaw [Nonempty X] [Nonempty Y] :
    TableLaw (Matrix.of fun (_ : X) (_ : Y) =>
      ((Fintype.card X : ℝ) * Fintype.card Y)⁻¹) := by
  constructor
  · intro x y
    simp only [Matrix.of_apply]
    positivity
  · simp only [Matrix.of_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc]
    exact mul_inv_cancel₀ (by positivity)

theorem disc_le_of_law (M : Matrix X Y ℝ) {μ : Matrix X Y ℝ} (hμ : TableLaw μ) :
    disc M ≤ rectangleNorm (weightedSign μ M) := by
  apply csInf_le _ (show rectangleNorm (weightedSign μ M) ∈
    {d : ℝ | ∃ ν, TableLaw ν ∧ d = rectangleNorm (weightedSign ν M)} from ⟨μ, hμ, rfl⟩)
  refine ⟨0, ?_⟩
  rintro _ ⟨ν, _, rfl⟩
  exact (abs_nonneg _).trans (rectangleNorm_ge _ ∅ ∅)

theorem weightedSign_mass {M μ : Matrix X Y ℝ} (h : Binary M) (hμ : TableLaw μ) :
    entryPair (weightedSign μ M) (tile Set.univ Set.univ) -
      2 * entryPair (weightedSign μ M) M = 1 := by
  rw [← hμ.2]
  unfold entryPair
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [tile_apply, bit_of_mem (Set.mem_univ x), bit_of_mem (Set.mem_univ y)]
  rcases h x y with e|e <;> simp only [weightedSign, Matrix.of_apply, e] <;> ring

theorem law_srr_lower {M μ : Matrix X Y ℝ} (h : Binary M) (hμ : TableLaw μ) :
    1 ≤ (2 * (srr M : ℝ) + 1) * rectangleNorm (weightedSign μ M) := by
  have ht := (le_abs_self _).trans (rectangleNorm_ge (weightedSign μ M) Set.univ Set.univ)
  have hl := (neg_le_abs _).trans (signedDual (srr_spec h) (weightedSign μ M))
  linarith only [weightedSign_mass h hμ, ht, hl]

theorem disc_srr_lower [Nonempty X] [Nonempty Y] {M : Matrix X Y ℝ} (h : Binary M) :
    1 / (2 * (srr M : ℝ) + 1) ≤ disc M := by
  unfold disc
  refine le_csInf ⟨_, _, uniformTableLaw, rfl⟩ ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact (div_le_iff₀' (by positivity)).mpr (law_srr_lower h hμ)

end LogRankSignedRectangleAndTensorSystems
