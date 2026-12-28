import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

def moment (m : ℕ) (b : ℝ) (F : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ u in b..s, (s-u)^m * F u

theorem moment_zero (b : ℝ) (F : ℝ → ℝ) (s : ℝ) :
    moment 0 b F s = ∫ u in b..s, F u := by simp [moment]

theorem moment_step (m : ℕ) (b : ℝ) {F : ℝ → ℝ} (hF : Continuous F) :
    moment (m+1) b F = fun s => s * moment m b F s -
      moment m b (fun x => x*F x) s := by
  funext s
  have a : Continuous fun u => s*((s-u)^m * F u) := by fun_prop
  have c : Continuous fun u => (s-u)^m * (u * F u) := by fun_prop
  unfold moment
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (a.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
  congr 1
  ext u
  rw [pow_succ]
  ring

theorem moment_base (b s : ℝ) {F : ℝ → ℝ} (hF : Continuous F) :
    HasDerivAt (moment 0 b F) (F s) s := by
  have he : moment 0 b F = fun z => ∫ u in b..z, F u := funext (moment_zero b F)
  rw [he]
  exact intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
    (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt

theorem moment_deriv (m : ℕ) (b s : ℝ) {F : ℝ → ℝ} (hF : Continuous F) :
    HasDerivAt (moment (m+1) b F) (((m:ℝ)+1) * moment m b F s) s := by
  induction m generalizing F with
  | zero =>
    rw [moment_step _ b hF]
    convert ((hasDerivAt_id' s).mul (moment_base b s hF)).sub
      (moment_base b s (continuous_id.mul hF)) using 1
    · rfl
    simp
  | succ m ih =>
    rw [moment_step (m+1) b hF]
    convert ((hasDerivAt_id' s).mul (ih hF)).sub
      (ih (continuous_id.mul hF)) using 1
    · rfl
    rw [Nat.cast_succ,show id * F = (fun x => x*F x) by rfl]
    rw [moment_step m b hF]
    ring

/-- Integral substitution including the radial Jacobian, with a lower cutoff. -/
theorem radial_moment (m : ℕ) {b s : ℝ} (hb : b < s)
    {F : ℝ → ℝ} (hF : Continuous F) (hz : ∀ u, u < b → F u = 0) :
    2 * (∫ y in Set.Ioi (0:ℝ), y^(2*m+1) * F (s-y^2)) = moment m b F s := by
  let a := Real.sqrt (s-b)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hsq : a^2 = s-b := Real.sq_sqrt (by linarith)
  have he : (∫ y in Set.Ioi (0:ℝ), y^(2*m+1) * F (s-y^2)) =
      ∫ y in (0:ℝ)..a, y^(2*m+1) * F (s-y^2) := by
    rw [intervalIntegral.integral_of_le ha]
    apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      measurableSet_Ioi Set.Ioc_subset_Ioi_self
    intro y hy
    have h : a < y := lt_of_not_ge (fun h => hy.2 ⟨hy.1,h⟩)
    rw [hz _ (by nlinarith only [hsq,pow_lt_pow_left₀ h ha (by decide : 2 ≠ 0)]),mul_zero]
  let g := fun u => (s-u)^m * F u
  have hg : Continuous g := by unfold g; fun_prop
  have hd (x : ℝ) (_ : x ∈ Set.uIcc (0:ℝ) a) :
      HasDerivAt (fun y => s-y^2) (-2*x) x := by
    convert ((hasDerivAt_id' x).pow 2).const_sub s using 1
    norm_num
  have h := intervalIntegral.integral_comp_mul_deriv hd
    (show ContinuousOn (fun x => -2*x) _ by fun_prop) hg
  have heq : (fun x : ℝ => (g ∘ (fun y => s-y^2)) x * (-2*x)) =
      fun x => -2 * (x^(2*m+1) * F (s-x^2)) := by
    funext x
    simp only [Function.comp_apply,g,sub_sub_cancel,pow_succ,pow_mul]
    ring
  rw [heq,intervalIntegral.integral_const_mul,zero_pow (by decide : 2 ≠ 0),sub_zero,hsq,
    sub_sub_cancel,intervalIntegral.integral_symm b s] at h
  rw [he]
  change _ = ∫ u in b..s, g u
  linarith only [h]

end KneserPoulsenHigherLiftSystems
