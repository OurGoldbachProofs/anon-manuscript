import Mathlib
import DiagonalRamseyBookDescent.DrbWallShape

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

theorem wallCheckRight (g : ℝ → ℝ) {μ : ℝ} (hμ : 0 < μ) (hu : μ < 1) :
    ∃ κ, wallTest (wallSampled g) wallRoof wallSlope (1) (1) μ κ := by
  by_cases e0 : μ ≤ 163/500
  · refine ⟨_, wallTestFromSupport (by norm_num) hu (by norm_num) (by norm_num)
      (wallSource6 g) wallCutRight ?_ ?_⟩
    · have h1 := wallLogTangent hμ (a := 500/163) (c := 1118407/1000000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      have h2 := wallLogTangent (sub_pos.mpr hu) (a := 500/337) (c := 394221/1000000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      norm_num [wallRoof]
      linarith only [h1, h2, e0, hμ]
    · norm_num [wallRoof]
      linarith only [hμ, e0]
  by_cases e1 : μ ≤ 187/500
  · refine ⟨_, wallTestFromSupport (by norm_num) hu (by norm_num) (by norm_num)
      (wallSource4 g) wallCutRight ?_ ?_⟩
    · have h1 := wallLogTangent hμ (a := 500/187) (c := 245403/250000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      have h2 := wallLogTangent (sub_pos.mpr hu) (a := 500/313) (c := 58497/125000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      norm_num [wallRoof]
      linarith only [h1, h2, e1, e0]
    · norm_num [wallRoof]
      linarith only [e0, e1]
  by_cases e2 : μ ≤ 413/1000
  · refine ⟨_, wallTestFromSupport (by norm_num) hu (by norm_num) (by norm_num)
      (wallSource3 g) wallCutRight ?_ ?_⟩
    · have h1 := wallLogTangent hμ (a := 1000/413) (c := 441391/500000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      have h2 := wallLogTangent (sub_pos.mpr hu) (a := 1000/587) (c := 33261/62500) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      norm_num [wallRoof]
      linarith only [h1, h2, e2, e1]
    · norm_num [wallRoof]
      linarith only [e1, e2]
  by_cases e3 : μ ≤ 493/1000
  · refine ⟨_, wallTestFromSupport (by norm_num) hu (by norm_num) (by norm_num)
      (wallSource2 g) wallCutRight ?_ ?_⟩
    · have h1 := wallLogTangent hμ (a := 1000/493) (c := 70627/100000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      have h2 := wallLogTangent (sub_pos.mpr hu) (a := 1000/507) (c := 678343/1000000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      norm_num [wallRoof]
      linarith only [h1, h2, e3, e2]
    · norm_num [wallRoof]
      linarith only [e2, e3]
  · refine ⟨_, wallTestFromSupport (by norm_num) hu (by norm_num) (by norm_num)
      (wallSource1 g) wallCutRight ?_ ?_⟩
    · have h1 := wallLogTangent hμ (a := 15/8) (c := 627837/1000000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      have h2 := wallLogTangent (sub_pos.mpr hu) (a := 15/7) (c := 380503/500000) (by norm_num)
        (by apply wallLogWitness <;> norm_num)
      norm_num [wallRoof]
      linarith only [h1, h2, hu, e3]
    · norm_num [wallRoof]
      linarith only [e3, hu]

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.wallCheckRight
