import ThinPrimeBV.PastSixth.Reduction
import ThinPrimeBV.PastSixth.Weights
import ThinPrimeBV.PastSixth.Frequencies

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ThinPrimeBV.PastSixth

/-- The weights, local densities and archimedean masses can be supplied separately. -/
theorem diagonal_reduction (c d : ℕ) (weight : ℕ → ℕ → ℝ)
    (density : ℕ → ℕ → ℝ) (area : ℕ → ℝ) {t : ℚ} (hl : 1/6 ≤ t) (ht : t < 7/36)
    (input : ∀ (C : ℕ) (δ : ℚ), 0 < δ → δ < 1/3 →
      ∃ z : Reduction.Pieces,
      Reduction.Decomposition (Reduction.diagonal c d weight density area)
        (Reduction.divisible t) true C t δ z ∧ Reduction.SplitEstimates t δ z) :
    Reduction.BV (Reduction.diagonal c d weight density area) (Reduction.divisible t) true :=
  Reduction.factored hl ht input

theorem sample_split :
    Levels.Window (19/100) (1/3) (4/25) ∧ (1:ℚ)/6 < 19/100 := by
  constructor
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      Or.inl (by norm_num), Or.inr (by norm_num)⟩
  norm_num

end ThinPrimeBV.PastSixth
