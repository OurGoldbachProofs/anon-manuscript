import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Ratio

def Small (n : ℕ) (l : ℝ) : Prop := 0 ≤ l ∧ l * 8^n ≤ 1/256

theorem Small.le {n : ℕ} {l : ℝ} (hl : Small n l) : l ≤ 1/256 :=
  (le_mul_of_one_le_right hl.1 (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8))).trans hl.2

theorem Small.scaled {n : ℕ} {l D R : ℝ} (hl : Small n l)
    (hd : 0 ≤ D) (hu : D ≤ 20*R) : l*D ≤ R/8 := by
  linarith only [hd,hu,mul_le_mul_of_nonneg_right hl.le hd]

theorem power_band (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) :
    (1+u)^n - (1-u)^n ≤ 2*((2:ℝ)^n-1)*u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1+u by linarith)
    have b : 0 ≤ (2:ℝ)^n-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have c := mul_le_mul_of_nonneg_right (show 1+u ≤ 2 by linarith) (mul_nonneg b hu)
    have d := mul_le_mul_of_nonneg_left
      (pow_le_one₀ (show 0 ≤ 1-u by linarith) (show 1-u ≤ 1 by linarith) (n := n)) hu
    rw [pow_succ,pow_succ,pow_succ]
    linarith only [a,c,d]

theorem bands (n : ℕ) {l R D : ℝ} (hl : Small n l) (hr : 0 < R)
    (hd : 0 ≤ D) (hu : D ≤ 20*R) :
    let gap := (R+2*l*D)^n - (R-2*l*D)^n
    5*R*gap ≤ D*R^n ∧ gap ≤ (R/4)^n := by
  let u := 2*l*D/R
  have h0 : 0 ≤ u := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hl.1) hd) hr.le
  have h1 : u ≤ 1 := (div_le_iff₀ hr).mpr (by linarith only [hl.scaled hd hu,hr])
  have h4 : 0 < (4:ℝ)^n := by positivity
  have h8 : l * 2^n * 4^n ≤ 1/256 := by
    rw [mul_assoc,← mul_pow]
    norm_num
    exact hl.2
  have h : (1+u)^n - (1-u)^n ≤ D/R / (64*4^n) := by
    refine (power_band n h0 h1).trans ?_
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 64*4^n)).mpr
    have aux := mul_le_mul_of_nonneg_right h8 hd
    have hpos := mul_nonneg (mul_nonneg hl.1 hd) h4.le
    unfold u
    field_simp
    linarith only [aux,hpos]
  have hp : (R+2*l*D)^n - (R-2*l*D)^n ≤ D/R / (64*4^n) * R^n := by
    convert mul_le_mul_of_nonneg_right h (pow_nonneg hr.le n) using 1
    rw [sub_mul,← mul_pow,← mul_pow]
    congr 2 <;> unfold u <;> field_simp
  dsimp only
  constructor
  · refine (mul_le_mul_of_nonneg_left hp (show 0 ≤ 5*R by positivity)).trans ?_
    have hv : (1:ℝ) ≤ 4^n := one_le_pow₀ (by norm_num)
    have hh := mul_le_mul_of_nonneg_right hv hd
    field_simp
    linarith only [hh,hd]
  · refine hp.trans ?_
    rw [div_pow]
    field_simp
    linarith only [hu,hr]

variable {E : Type*} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] (μ : MeasureTheory.Measure E)
  [MeasureTheory.Measure.IsAddHaarMeasure μ]

def vol (r : ℝ) : ℝ := μ.real (Metric.closedBall 0 r)

theorem at_center (p : E) (r : ℝ) : μ.real (Metric.closedBall p r) = vol μ r :=
  MeasureTheory.Measure.addHaar_real_closedBall_center μ p r

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem volume_bands {l R D : ℝ} (hl : Small (Module.finrank ℝ E) l) (hr : 0 < R)
    (hd : 0 ≤ D) (hu : D ≤ 20*R) :
    let gap := vol μ (R+2*l*D) - vol μ (R-2*l*D)
    5*R*gap ≤ D*vol μ R ∧ gap ≤ vol μ (R/4) := by
  have h := bands _ hl hr hd hu
  have hp := hl.scaled hd hu
  have hn := mul_nonneg hl.1 hd
  have hunit : 0 ≤ μ.real (Metric.closedBall (0:E) 1) := MeasureTheory.measureReal_nonneg
  dsimp only [vol]
  rw [MeasureTheory.Measure.addHaar_real_closedBall' μ _ (show 0 ≤ R+2*l*D by linarith),
    MeasureTheory.Measure.addHaar_real_closedBall' μ _ (show 0 ≤ R-2*l*D by linarith),
    MeasureTheory.Measure.addHaar_real_closedBall' μ _ hr.le,
    MeasureTheory.Measure.addHaar_real_closedBall' μ _ (show 0 ≤ R/4 by linarith),← sub_mul]
  constructor
  · rw [← mul_assoc,← mul_assoc D]
    exact mul_le_mul_of_nonneg_right h.1 hunit
  · exact mul_le_mul_of_nonneg_right h.2 hunit

end Ratio

end KneserPoulsenHigherLiftSystems
