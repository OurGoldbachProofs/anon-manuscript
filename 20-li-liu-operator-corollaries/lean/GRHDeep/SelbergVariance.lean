module

public import GRHDeep.ShiftEnergy

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open GRHPillars MeasureTheory Set Filter
open scoped Classical

open Chebyshev Sharp
namespace Local
variable {X h a b : ℝ}

lemma square_int {f : ℝ → ℝ} (hf : Monotone f) (hab : a ≤ b) (h c : ℝ) :
    IntervalIntegrable (fun x => (f (x+h) - f x - c)^2) volume a b := by
  let M := |f (b+h)| + |f (a+h)| + |f b| + |f a| + |c|
  have hm : Measurable (fun x => (f (x+h) - f x - c)^2) :=
    (((hf.measurable.comp (measurable_id.add_const h)).sub hf.measurable).sub
      measurable_const).pow_const _
  apply IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M^2)) hm.aestronglyMeasurable
  rw [uIoc_of_le hab]
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  unfold M
  apply abs_le.mpr
  have hx₁ := hf hx.1.le
  have hx₂ := hf hx.2
  have hx₃ := hf (add_le_add_left hx.1.le h)
  have hx₄ := hf (add_le_add_left hx.2 h)
  constructor <;> linarith [le_abs_self (f (b+h)),neg_le_abs (f (a+h)),
    le_abs_self (f b),neg_le_abs (f a),le_abs_self c,neg_le_abs c,
    abs_nonneg (f (b+h)),abs_nonneg (f (a+h)),abs_nonneg (f a),abs_nonneg (f b)]

lemma unit_cumul (x : ℝ) :
    cumul (charCoeff (1 : DirichletCharacter ℂ 1)) x =
      ((psi x - (⌊x⌋₊+1) : ℝ) : ℂ) := by
  have he : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Ioc 0 ⌊x⌋₊) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    omega
  have hu (n : ℕ) : (1 : DirichletCharacter ℂ 1) n = 1 :=
    congrFun (DirichletCharacter.modOne_eq_one (χ := (1 : DirichletCharacter ℂ 1))) n
  rw [cumul_eq]
  rw [cumul, he, Finset.sum_insert (by simp)]
  simp [twist, hu, psi]

lemma approximate_psi (hg : PrimitiveGRH) (hX : 4 ≤ X) {x : ℝ} (hx : X ≤ x) (hy : x ≤ 8*X) :
    ‖((psi x - x : ℝ) : ℂ) - perronPrefix X (1 : DirichletCharacter ℂ 1) x‖ ≤
      5 * Real.log (3*X) := by
  have he := prefix_diff hg hX (1 : DirichletCharacter ℂ 1) hx hy
  rw [unit_cumul] at he
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add le_rfl he).trans ?_)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sub_sub_sub_cancel_left,
    abs_of_nonneg (by linarith [Nat.lt_floor_add_one x])]
  linarith [Nat.floor_le (by linarith : 0 ≤ x), one_le_log (by linarith : 4 ≤ 3*X)]

lemma psi_step (hg : PrimitiveGRH) (hX : 4 ≤ X) (hh : 1 ≤ h) (hu : h ≤ X)
    {x : ℝ} (hx : x ∈ Icc X (2*X)) :
    let F := perronPrefix X (1 : DirichletCharacter ℂ 1)
    (psi (x+h) - psi x - h)^2 ≤ 200 * Real.log (3*X)^2 + 2*‖F (x+h)-F x‖^2 := by
  intro F
  let E (t : ℝ) := ((psi t - t : ℝ) : ℂ) - F t
  have he : ‖E (x+h) - E x‖ ≤ 10*Real.log (3*X) := by
    refine (norm_sub_le _ _).trans ?_
    have h₁ : ‖E (x+h)‖ ≤ 5*Real.log (3*X) :=
      approximate_psi hg hX (by linarith [hx.1]) (by linarith [hx.2])
    have h₂ : ‖E x‖ ≤ 5*Real.log (3*X) :=
      approximate_psi hg hX hx.1 (by linarith [hx.2])
    linarith only [h₁,h₂]
  have hw := square_add (E (x+h)-E x) (F (x+h)-F x)
  rw [show E (x+h)-E x + (F (x+h)-F x) = ((psi (x+h)-psi x-h : ℝ) : ℂ) by
    unfold E; push_cast; ring, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hw
  linarith only [hw,pow_le_pow_left₀ (norm_nonneg _) he 2]

end Local

open Local

/-- Selberg variance for the sharp real window (x,x+h], including prime powers. -/
theorem selberg_variance (hg : PrimitiveGRH) (X h : ℝ) (hX : 4 ≤ X)
    (hh : 1 ≤ h) (hu : h ≤ X) :
    (∫ x in X..2*X, (psi (x+h) - psi x - h)^2) ≤
      10^41 * h * X * Real.log (3*X)^2 := by
  let F := perronPrefix X (1 : DirichletCharacter ℂ 1)
  have ha : 0 < X := by linarith
  have hab : X ≤ 2*X := by linarith
  have hh0 : 0 < h := by linarith
  have hc : ContinuousOn F (Ioi 0) := prefix_cont hg hX _
  have hi := step_int hc ha hab hh0.le
  have he := prefix_energy hg hX (q := 1) (by push_cast; linarith) 1 hh0 hu
  have he' : (∫ x in X..2*X, ‖F (x+h)-F x‖^2) ≤
      10^40 * Real.log (3*X)^2 * h * X := by
    rw [intervalIntegral.integral_of_le hab]
    have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by linarith : X ≤ 6*X)).mp (step_int hc ha (by linarith) hh0.le)
    exact (setIntegral_mono_set hi' (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ hx => Ioc_subset_Ioc le_rfl (by linarith) hx)).trans he
  refine (intervalIntegral.integral_mono_on hab (square_int psi_mono hab h h)
    (intervalIntegrable_const.add (hi.const_mul 2)) (fun x hx => psi_step hg hX hh hu hx)).trans ?_
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul 2),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
  linarith only [he', mul_le_mul_of_nonneg_right hh
    (show 0 ≤ X*Real.log (3*X)^2 by positivity),show 0 ≤ X*Real.log (3*X)^2 by positivity]

end
end GRHDeep
