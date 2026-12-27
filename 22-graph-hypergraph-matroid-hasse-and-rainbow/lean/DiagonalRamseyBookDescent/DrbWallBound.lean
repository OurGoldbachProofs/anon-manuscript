import Mathlib
import DiagonalRamseyBookDescent.DrbWallLeft
import DiagonalRamseyBookDescent.DrbWallMiddle
import DiagonalRamseyBookDescent.DrbWallRight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

theorem wallCheckZero {f F D : ℝ → ℝ} {s t μ κ : ℝ} (hμ : 0 < μ) (hu : μ < 1)
    (h : wallTest f F D s t μ κ) (h0 : F 0 = 0) : wallTest f F D s 0 μ κ := by
  refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
  rw [h0, zero_mul, sub_zero]
  exact mul_nonneg h.1 (neg_nonneg.mpr
    (Real.log_nonpos (sub_nonneg.mpr hu.le) (by linarith)))

theorem wallKnotTests (g : ℝ → ℝ) :
    wallVertexTests (wallSampled g) wallRoof wallSlope wallKnots := by
  intro s hs hs0 _ μ hμ hu t ht _ hts
  simp only [wallKnots, Finset.mem_insert, Finset.mem_singleton] at hs ht
  rcases hs with rfl | rfl | rfl
  · exact False.elim ((lt_irrefl _) hs0)
  · rcases ht with rfl | rfl | rfl
    · obtain ⟨κ, hκ⟩ := wallCheckLeft g hμ hu
      exact ⟨κ, wallCheckZero hμ hu hκ wallRoofPiecewise.1⟩
    · exact wallCheckLeft g hμ hu
    · norm_num at hts
  · rcases ht with rfl | rfl | rfl
    · obtain ⟨κ, hκ⟩ := wallCheckRight g hμ hu
      exact ⟨κ, wallCheckZero hμ hu hκ wallRoofPiecewise.1⟩
    · exact wallCheckMiddle g hμ hu
    · exact wallCheckRight g hμ hu

theorem wallSampleBound (g : ℝ → ℝ) :
    ENNReal.ofReal (243/200) ≤ ⨅ n, wallDepth (wallSampled g) n (1/2) 1 := by
  have hs : Real.log 2 ≤ wallSlope 1 := by
    norm_num [wallSlope]
    linarith [Real.log_two_lt_d9]
  have hb := wallPolygonCriterion wallRoofSupport wallRoofPiecewise (wallKnotTests g) hs
  rwa [show wallRoof 1 = 243/200 by norm_num [wallRoof]] at hb

theorem wallSampleFixed (g : ℝ → ℝ) :
    ENNReal.ofReal (243/200) ≤ (wallOperator (wallSampled g)).gfp (1/2) 1 := by
  rw [← wallGreatestFixedPoint]
  exact wallSampleBound g

theorem wallEveryDepth (g : ℝ → ℝ) (n : ℕ) {z : ℝ}
    (h : wallFeasible (wallSampled g) (wallDepth (wallSampled g) n) (1/2) 1 z) :
    243/200 ≤ z := by
  have h₁ : ENNReal.ofReal (243/200) ≤ wallDepth (wallSampled g) (n+1) (1/2) 1 :=
    (wallSampleBound g).trans (iInf_le _ (n+1))
  have h₂ : wallDepth (wallSampled g) (n+1) (1/2) 1 ≤ ENNReal.ofReal z := by
    change sInf (wallCosts _ _ _ _) ≤ _
    exact sInf_le ⟨z, h, rfl⟩
  exact (ENNReal.ofReal_le_ofReal_iff h.2.1.le).mp (h₁.trans h₂)

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.wallCheckZero
#print axioms DiagonalRamseyBookDescent.wallKnotTests
#print axioms DiagonalRamseyBookDescent.wallSampleBound
#print axioms DiagonalRamseyBookDescent.wallSampleFixed
#print axioms DiagonalRamseyBookDescent.wallEveryDepth
