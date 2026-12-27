import Mathlib
import DiagonalRamseyBookDescent.DrbWallShape

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

theorem wallCheckMiddle (g : ℝ → ℝ) {μ : ℝ} (hμ : 0 < μ) (hu : μ < 1) :
    ∃ κ, wallTest (wallSampled g) wallRoof wallSlope (1) (3/5) μ κ := by
  by_cases e0 : μ ≤ 273/1000
  · refine ⟨_, wallTestFromSupport (by norm_num) hu (by norm_num) (by norm_num)
      (wallSource6 g) wallCutRight ?_ ?_⟩
    · have h1 := wallLogTangent hμ (a := 1000/273) (c := 323749/250000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      have h2 := wallLogTangent (sub_pos.mpr hu) (a := 1000/727) (c := 31863/100000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      norm_num [wallRoof]
      linarith only [h1, h2, e0, hμ]
    · norm_num [wallRoof]
      linarith only [hμ, e0]
  by_cases e1 : μ ≤ 169/500
  · refine ⟨_, wallTestFromSupport (by norm_num) hu (by norm_num) (by norm_num)
      (wallSource4 g) wallCutRight ?_ ?_⟩
    · have h1 := wallLogTangent hμ (a := 500/169) (c := 541207/500000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      have h2 := wallLogTangent (sub_pos.mpr hu) (a := 500/331) (c := 412157/1000000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      norm_num [wallRoof]
      linarith only [h1, h2, e1, e0]
    · norm_num [wallRoof]
      linarith only [e0, e1]
  by_cases e2 : μ ≤ 87/200
  · refine ⟨_, wallTestFromSupport (by norm_num) hu (by norm_num) (by norm_num)
      (wallSource3 g) wallCutRight ?_ ?_⟩
    · have h1 := wallLogTangent hμ (a := 200/87) (c := 831057/1000000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      have h2 := wallLogTangent (sub_pos.mpr hu) (a := 200/113) (c := 570293/1000000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      norm_num [wallRoof]
      linarith only [h1, h2, e2, e1]
    · norm_num [wallRoof]
      linarith only [e1, e2]
  · refine ⟨_, wallTestFromSupport (by norm_num) hu (by norm_num) (by norm_num)
      (wallSource2 g) wallCutRight ?_ ?_⟩
    · have h1 := wallLogTangent hμ (a := 9/4) (c := 809647/1000000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      have h2 := wallLogTangent (sub_pos.mpr hu) (a := 9/5) (c := 73389/125000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      norm_num [wallRoof]
      linarith only [h1, h2, hu, e2]
    · norm_num [wallRoof]
      linarith only [e2, hu]

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.wallCheckMiddle
