import Mathlib
import DiagonalRamseyBookDescent.DrbWallShape

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

theorem wallCheckLeft (g : ℝ → ℝ) {μ : ℝ} (hμ : 0 < μ) (hu : μ < 1) :
    ∃ κ, wallTest (wallSampled g) wallRoof wallSlope (3/5) (3/5) μ κ := by
  by_cases e0 : μ ≤ 61/200
  · refine ⟨_, wallTestFromSupport (by norm_num) hu (by norm_num) (by norm_num)
      (wallSource8 g) wallCutLeft ?_ ?_⟩
    · have h1 := wallLogTangent hμ (a := 200/61) (c := 1184693/1000000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      have h2 := wallLogTangent (sub_pos.mpr hu) (a := 200/139) (c := 5681/15625) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      norm_num [wallRoof]
      linarith only [h1, h2, e0, hμ]
    · norm_num [wallRoof]
      linarith only [hμ, e0]
  by_cases e1 : μ ≤ 181/500
  · refine ⟨_, wallTestFromSupport (by norm_num) hu (by norm_num) (by norm_num)
      (wallSource6 g) wallCutLeft ?_ ?_⟩
    · have h1 := wallLogTangent hμ (a := 500/181) (c := 1014097/1000000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      have h2 := wallLogTangent (sub_pos.mpr hu) (a := 500/319) (c := 224511/500000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      norm_num [wallRoof]
      linarith only [h1, h2, e1, e0]
    · norm_num [wallRoof]
      linarith only [e0, e1]
  by_cases e2 : μ ≤ 87/200
  · refine ⟨_, wallTestFromSupport (by norm_num) hu (by norm_num) (by norm_num)
      (wallSource5 g) wallCutLeft ?_ ?_⟩
    · have h1 := wallLogTangent hμ (a := 200/87) (c := 831057/1000000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      have h2 := wallLogTangent (sub_pos.mpr hu) (a := 200/113) (c := 570293/1000000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      norm_num [wallRoof]
      linarith only [h1, h2, e2, e1]
    · norm_num [wallRoof]
      linarith only [e1, e2]
  · refine ⟨_, wallTestFromSupport (by norm_num) hu (by norm_num) (by norm_num)
      (wallSource4 g) wallCutLeft ?_ ?_⟩
    · have h1 := wallLogTangent hμ (a := 13/6) (c := 772023/1000000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      have h2 := wallLogTangent (sub_pos.mpr hu) (a := 13/7) (c := 618291/1000000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      norm_num [wallRoof]
      linarith only [h1, h2, hu, e2]
    · norm_num [wallRoof]
      linarith only [e2, hu]

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.wallCheckLeft
