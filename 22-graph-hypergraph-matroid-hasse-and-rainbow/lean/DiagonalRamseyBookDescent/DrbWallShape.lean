import Mathlib
import DiagonalRamseyBookDescent.DrbWallSource

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

noncomputable def wallRoof (s : ℝ) : ℝ := min (57/40*s) (63/200 + 9/10*s)

noncomputable def wallSlope (s : ℝ) : ℝ := if s ≤ 3/5 then 57/40 else 9/10

noncomputable def wallKnots : Finset ℝ := {0, 3/5, 1}

theorem wallRoofLeft {s : ℝ} (h : s ≤ 3/5) :
    wallRoof s = 57/40*s := min_eq_left (by linarith)

theorem wallRoofRight {s : ℝ} (h : 3/5 ≤ s) :
    wallRoof s = 63/200 + 9/10*s := min_eq_right (by linarith)

theorem wallRoofSupport : wallSupport wallRoof wallSlope := by
  constructor
  · unfold wallRoof
    fun_prop
  intro x y _ _ _
  unfold wallSlope
  split
  next h =>
    rw [wallRoofLeft h]
    exact (min_le_left _ _).trans (by linarith)
  next h =>
    rw [wallRoofRight (le_of_not_ge h)]
    exact (min_le_right _ _).trans (by linarith)

theorem wallRoofPiecewise : wallPiecewise wallRoof wallSlope wallKnots := by
  refine ⟨by norm_num [wallRoof], by simp [wallKnots], ?_⟩
  intro x hx h1
  rcases le_or_gt x (3/5) with h | h
  · refine ⟨0, by simp [wallKnots], 3/5, by simp [wallKnots], le_rfl, hx, h, by norm_num,
      ?_, ?_, ?_, 57/40, ?_⟩
    · intro v hv hvx
      simp only [wallKnots, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> linarith
    · norm_num [wallSlope, h]
    · norm_num [wallSlope, h]
    · intro y hy
      rw [wallRoofLeft hy.2, wallRoofLeft (by norm_num : (0:ℝ) ≤ 3/5)]
      ring
  · refine ⟨3/5, by simp [wallKnots], 1, by simp [wallKnots], by norm_num,
      h, h1, le_rfl, ?_, ?_, ?_, 9/10, ?_⟩
    · intro v hv hvx
      simp only [wallKnots, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> linarith
    · norm_num [wallSlope, not_le.mpr h, wallCut]
      linarith [Real.exp_le_exp.mpr (show -(57/40:ℝ) ≤ -(9/10) by norm_num)]
    · norm_num [wallSlope, not_le.mpr h]
    · intro y hy
      rw [wallRoofRight hy.1, wallRoofRight (s := 3/5) le_rfl]
      ring

theorem wallCutLeft :
    (271/1000 : ℝ) ≤ -Real.log (wallCut (wallSlope (3/5))) := by
  norm_num [wallSlope]
  apply wallDensityCost (ρ := 239/1000) (by norm_num) (by norm_num)
  · apply wallLogWitness <;> norm_num
  · apply wallLogWitness <;> norm_num

theorem wallCutRight :
    (518/1000 : ℝ) ≤ -Real.log (wallCut (wallSlope 1)) := by
  norm_num [wallSlope]
  apply wallDensityCost (ρ := 405/1000) (by norm_num) (by norm_num)
  · apply wallLogWitness <;> norm_num
  · apply wallLogWitness <;> norm_num

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.wallRoofLeft
#print axioms DiagonalRamseyBookDescent.wallRoofRight
#print axioms DiagonalRamseyBookDescent.wallRoofSupport
#print axioms DiagonalRamseyBookDescent.wallRoofPiecewise
#print axioms DiagonalRamseyBookDescent.wallCutLeft
#print axioms DiagonalRamseyBookDescent.wallCutRight
