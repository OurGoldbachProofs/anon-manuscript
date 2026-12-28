import KneserPoulsenHigherLiftSystems.KphDifference
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Real

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Smoothing

variable (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ]

def blur (a t : ℝ) := ∫ y, (max (t+y) 0)^a ∂μ

def mesh (n : ℕ) : ℝ := n+1

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem mesh_top : Filter.Tendsto mesh Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ mesh n by unfold mesh; linarith)
    tendsto_natCast_atTop_atTop

theorem envelope {a c : ℝ} (ha : 0 ≤ a) (hu : a ≤ 2) (hc : 0 ≤ c) (n : ℕ) (y : ℝ) :
    ‖(max (c+y/mesh n) 0)^a‖ ≤ 2*(1+c)^2 + 2*y^2 := by
  have h1 : 1 ≤ mesh n := by unfold mesh; simp
  have h2 : y/mesh n ≤ |y| :=
    (div_le_div_of_nonneg_right (le_abs_self y) (mesh_pos _).le).trans
      (div_le_self (abs_nonneg _) h1)
  have h3 := abs_nonneg y
  have h4 : max (c+y/mesh n) 0 ≤ 1+c+|y| := max_le (by linarith) (by linarith)
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
  refine (Real.rpow_le_rpow (le_max_right _ _) h4 ha).trans
    ((Real.rpow_le_rpow_of_exponent_le (by linarith) hu).trans ?_)
  rw [Real.rpow_two]
  linarith only [sq_nonneg (1+c-|y|),sq_abs y]

theorem scaling (hM : MeasureTheory.Integrable (fun y => y^2) μ)
    {a c : ℝ} (ha : 0 ≤ a) (hu : a ≤ 2) (hc : 0 ≤ c) :
    Filter.Tendsto (fun n => blur μ a (c*mesh n) / (mesh n)^a)
      Filter.atTop (nhds (μ.real Set.univ * c^a)) := by
  let F (n : ℕ) (y : ℝ) := (max (c+y/mesh n) 0)^a
  have h (n : ℕ) : blur μ a (c*mesh n) / (mesh n)^a = ∫ y, F n y ∂μ := by
    unfold blur
    rw [← MeasureTheory.integral_div]
    congr 1
    funext y
    unfold F
    rw [← Real.div_rpow (le_max_right _ _) (mesh_pos _).le,← max_div_div_right (mesh_pos _).le,
      add_div,mul_div_cancel_right₀ _ (mesh_pos _).ne',zero_div]
  simp_rw [h]
  have hconst : μ.real Set.univ * c^a = (∫ _ : ℝ, c^a ∂μ) := by
    rw [MeasureTheory.integral_const,smul_eq_mul]
  rw [hconst]
  apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun y => 2*(1+c)^2 + 2*y^2)
  · intro n
    have hcont : Continuous (F n) :=
      (Real.continuous_rpow_const ha).comp (show Continuous (fun y => max (c+y/mesh n) 0) by
        fun_prop)
    exact hcont.aestronglyMeasurable
  · exact (MeasureTheory.integrable_const _).add (hM.const_mul 2)
  · exact fun n => MeasureTheory.ae_of_all _ (envelope ha hu hc n)
  · apply MeasureTheory.ae_of_all
    intro y
    have hd := (tendsto_const_nhds (x := y)).div_atTop mesh_top
    have ht := (((tendsto_const_nhds (x := c)).add hd).max
      (tendsto_const_nhds (x := (0:ℝ)))).rpow_const (p := a) (Or.inr ha)
    simpa only [add_zero,max_eq_left hc] using ht

theorem scaled_step (hM : MeasureTheory.Integrable (fun y => y^2) μ)
    {a c : ℝ} (ha : 0 ≤ a) (hu : a ≤ 2) (hc : 0 ≤ c) (m : ℕ) :
    Filter.Tendsto (fun n => ((step (mesh n))^[m]) (blur μ a) (c*mesh n) / (mesh n)^a)
      Filter.atTop (nhds (μ.real Set.univ * ((step 1)^[m]) (jet 1 a) c)) := by
  induction m generalizing c with
  | zero => simpa only [Function.iterate_zero_apply,jet,one_mul] using scaling μ hM ha hu hc
  | succ m ih =>
    have h := (ih (show 0 ≤ c+1 by linarith)).sub (ih hc)
    simp only [Function.iterate_succ_apply',step,add_mul,one_mul,← sub_div,← mul_sub] at h ⊢
    exact h

variable [NeZero μ]

theorem eventually_negative (hM : MeasureTheory.Integrable (fun y => y^2) μ)
    {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 2) (m : ℕ)
    (hn : ((step 1)^[m]) (jet 1 a) 1 < 0) :
    ∀ᶠ n in Filter.atTop, ((step (mesh n))^[m]) (blur μ a) (mesh n) < 0 := by
  have h := (scaled_step μ hM ha hu (show (0:ℝ) ≤ 1 by norm_num) m).eventually_lt_const
    (mul_neg_of_pos_of_neg MeasureTheory.measureReal_univ_pos hn)
  refine h.mono (fun n h' => ?_)
  rw [one_mul,div_lt_iff₀ (Real.rpow_pos_of_pos (mesh_pos _) _),zero_mul] at h'
  exact h'

/-- No finite nonzero positive mixture of translations with finite second moment
can restore the global forward-difference signs. -/
theorem obstruction (hM : MeasureTheory.Integrable (fun y => y^2) μ) :
    ∀ᶠ n in Filter.atTop,
      ((step (mesh n))^[2]) (blur μ (1/2)) (mesh n) < 0 ∧
      ((step (mesh n))^[3]) (blur μ (3/2)) (mesh n) < 0 := by
  exact Filter.Eventually.and
    (eventually_negative μ hM (by norm_num) (by norm_num) 2
      (four_strict (by norm_num) (by norm_num)))
    (eventually_negative μ hM (by norm_num) (by norm_num) 3
      (six_strict (by norm_num) (by norm_num)))

end Smoothing

end KneserPoulsenHigherLiftSystems
