module

/- Abel summation for reciprocal primes. Adapted from GRHPillars.PiAbel
   (Apache-2.0), using the prime count itself as the summatory function. -/

public import GRHPillars.PiLi

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open Finset Real MeasureTheory GRHPillars
open scoped Classical

/-- Sum of reciprocal primes in the given class, including the upper endpoint. -/
def reciprocalPrimes (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ Icc 0 ⌊x⌋₊ with p.Prime ∧ p % q = a % q, (p : ℝ)⁻¹

namespace AP

def indicator (q a p : ℕ) : ℝ :=
  if p.Prime ∧ p % q = a % q then 1 else 0

def li (x : ℝ) : ℝ := ∫ t in 2..x, 1 / log t

def discrepancy (q a : ℕ) (x : ℝ) : ℝ :=
  (progressionPi q a ⌊x⌋₊ : ℝ) - li x / q.totient

def centered (q a : ℕ) (x : ℝ) : ℝ :=
  reciprocalPrimes q a x - log (log x) / q.totient

theorem sum_indicator (q a X : ℕ) :
    (∑ p ∈ Icc 0 X, indicator q a p) = (progressionPi q a X : ℝ) := by
  rw [progressionPi, card_eq_sum_ones, sum_filter]
  simp [indicator]

theorem reciprocal_sum (q a : ℕ) (x : ℝ) :
    reciprocalPrimes q a x = ∑ p ∈ Icc 0 ⌊x⌋₊, (p : ℝ)⁻¹ * indicator q a p := by
  rw [reciprocalPrimes, sum_filter]
  simp [indicator]

variable {x y : ℝ}

theorem reciprocal_diff (q a : ℕ) (hxy : x ≤ y) :
    reciprocalPrimes q a y - reciprocalPrimes q a x =
      ∑ p ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, (p : ℝ)⁻¹ * indicator q a p := by
  have he : Icc 0 ⌊y⌋₊ \ Icc 0 ⌊x⌋₊ = Ioc ⌊x⌋₊ ⌊y⌋₊ := by
    ext p
    simp [and_comm]
  rw [reciprocal_sum, reciprocal_sum, ← he, sub_eq_iff_eq_add]
  exact (sum_sdiff (Icc_subset_Icc le_rfl (Nat.floor_mono hxy))).symm

theorem inv_deriv_int (hx : 2 ≤ x) (y : ℝ) :
    IntegrableOn (deriv fun t : ℝ => t⁻¹) (Set.Icc x y) := by
  refine ContinuousOn.integrableOn_Icc fun t ht => ContinuousWithinAt.congr ?_
    (fun _ _ => deriv_inv) deriv_inv
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero _ ht0
  exact ContinuousAt.continuousWithinAt (by fun_prop)

theorem reciprocal_abel (q a : ℕ) (hx : 2 ≤ x) (hxy : x ≤ y) :
    reciprocalPrimes q a y - reciprocalPrimes q a x =
      y⁻¹ * progressionPi q a ⌊y⌋₊ - x⁻¹ * progressionPi q a ⌊x⌋₊ -
      ∫ t in x..y, deriv (fun u : ℝ => u⁻¹) t * progressionPi q a ⌊t⌋₊ := by
  rw [reciprocal_diff q a hxy, sum_mul_eq_sub_sub_integral_mul (indicator q a)
    (f := fun u => u⁻¹) (by linarith) hxy (fun _ ht =>
      (hasDerivAt_inv (by linarith [ht.1])).differentiableAt) (inv_deriv_int hx y),
    ← intervalIntegral.integral_of_le hxy]
  simp_rw [sum_indicator]

theorem li_int (hx : 2 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t => 1 / log t) volume x y := by
  refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hxy] at ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hl : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
  fun_prop

theorem li_deriv (hx : 2 ≤ x) : HasDerivAt li (1 / log x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hl : log x ≠ 0 := (log_pos (by linarith)).ne'
  exact intervalIntegral.integral_hasDerivAt_right (li_int le_rfl hx)
    (StronglyMeasurable.stronglyMeasurableAtFilter (by fun_prop)) (by fun_prop)

theorem loglog_deriv (hx : 2 ≤ x) :
    HasDerivAt (fun t => log (log t)) (x⁻¹ * (1 / log x)) x := by
  simpa only [div_eq_mul_inv, one_mul] using
    (hasDerivAt_log (show x ≠ 0 by linarith)).log (log_pos (by linarith)).ne'

theorem loglog_abel (hx : 2 ≤ x) (hxy : x ≤ y) :
    log (log y) - log (log x) = y⁻¹ * li y - x⁻¹ * li x -
      ∫ t in x..y, deriv (fun u : ℝ => u⁻¹) t * li t := by
  have ht : ∀ t ∈ Set.uIcc x y, 2 ≤ t := by
    rw [Set.uIcc_of_le hxy]
    exact fun _ h => hx.trans h.1
  have hi := li_int hx hxy
  have hi' : IntervalIntegrable (fun t => t⁻¹ * (1 / log t)) volume x y := by
    refine hi.continuousOn_mul fun t h => ContinuousAt.continuousWithinAt ?_
    have : t ≠ 0 := by linarith [ht t h]
    fun_prop
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t h => loglog_deriv (ht t h)) hi']
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t => t⁻¹) (v := li) (fun t h =>
      (hasDerivAt_inv (show t ≠ 0 by linarith [ht t h])).differentiableAt.hasDerivAt)
    (fun t h => li_deriv (ht t h))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr (inv_deriv_int hx y)) hi

/-- Cancellation of the logarithmic integral leaves only prime-counting errors. -/
theorem centered_diff (q a : ℕ) (hx : 2 ≤ x) (hxy : x ≤ y) :
    centered q a y - centered q a x =
      y⁻¹ * discrepancy q a y - x⁻¹ * discrepancy q a x -
      ∫ t in x..y, deriv (fun u : ℝ => u⁻¹) t * discrepancy q a t := by
  have hd := (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr (inv_deriv_int hx y)
  have hp := integrableOn_mul_sum_Icc (indicator q a) (m := 0) (by linarith : 0 ≤ x)
    (inv_deriv_int hx y)
  simp_rw [sum_indicator] at hp
  have hpc := (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr hp
  have hli : ContinuousOn li (Set.uIcc x y) := by
    rw [Set.uIcc_of_le hxy]
    exact fun _ ht => (li_deriv (hx.trans ht.1)).continuousAt.continuousWithinAt
  unfold centered discrepancy
  simp_rw [mul_sub, ← mul_div_assoc]
  rw [intervalIntegral.integral_sub hpc ((hd.mul_continuousOn hli).div_const _),
    intervalIntegral.integral_div]
  rw [sub_sub_sub_comm, reciprocal_abel q a hx hxy, ← sub_div, loglog_abel hx hxy]
  ring

end AP
end
end GRHDeep
