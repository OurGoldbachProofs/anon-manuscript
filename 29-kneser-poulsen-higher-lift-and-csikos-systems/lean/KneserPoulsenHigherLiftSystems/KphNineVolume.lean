import KneserPoulsenHigherLiftSystems.KphBridge
import KneserPoulsenHigherLiftSystems.KphEndpoint

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Nine

def mid (i : Fin 9) : Space 1 := WithLp.toLp 2 ![(P i).1]

theorem mid_sq (i j : Fin 9) : edm mid i j = ((P i).1-(P j).1)^2 := by
  rw [edm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_one]
  simp [mid,Real.norm_eq_abs,sq_abs]

set_option maxHeartbeats 3000000 in
theorem mid_lower (i j : Fin 9) (h : i ≠ j) : 16 ≤ edm mid i j := by
  rw [mid_sq]
  fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num [P]

theorem midpoint_table (i j : Fin 9) :
    edm (vec ∘ Q) i j ≤ edm mid i j ∧ edm mid i j ≤ edm (vec ∘ P) i j := by
  by_cases h : i = j
  · simp [h,edm]
  constructor
  · rw [edm,← dist_eq_norm,Function.comp_apply,Function.comp_apply,vec_sq]
    exact (all_edges i j h).2.1.trans (mid_lower i j h)
  rw [mid_sq,edm,← dist_eq_norm,Function.comp_apply,Function.comp_apply,vec_sq]
  simp only [sq,Prod.fst_sub,Prod.snd_sub]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _))

/-- The counterexample to individual positivity satisfies the two global
volume inequalities for every choice of radii by a one-dimensional detour. -/
theorem all_radii (r : Fin 9 → ℝ) (hr : ∀ i, 0 ≤ r i) :
    MeasureTheory.volume.real (⋃ i, Metric.closedBall (vec (Q i)) (r i)) ≤
      MeasureTheory.volume.real (⋃ i, Metric.closedBall (vec (P i)) (r i)) ∧
    MeasureTheory.volume.real (⋂ i, Metric.closedBall (vec (P i)) (r i)) ≤
      MeasureTheory.volume.real (⋂ i, Metric.closedBall (vec (Q i)) (r i)) :=
  Soft.chain_volume 2 (Soft.planar_bridge 2 (by decide) mid midpoint_table) r hr

end Nine

end KneserPoulsenHigherLiftSystems
