module

public import GRHPillars.APPrimes

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open Finset Real MeasureTheory
open scoped Classical

/-- Number of primes in the residue class of `a`, including the upper endpoint. -/
def progressionPi (q a X : ℕ) : ℕ :=
  #{p ∈ Icc 0 X | p.Prime ∧ p % q = a % q}

theorem progressionPi_one (X : ℕ) : progressionPi 1 0 X = X.primeCounting := by
  rw [progressionPi, ← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext p
  simp [Nat.mem_primesLE, Nat.mod_one]

namespace PrimeAbel

def weight (q a p : ℕ) : ℝ :=
  if p.Prime ∧ p % q = a % q then log p else 0

theorem theta_sum (q a X : ℕ) :
    (∑ p ∈ Icc 0 X, weight q a p) = progressionTheta q a X := by
  rw [Icc_eq_cons_Ioc (Nat.zero_le X), sum_cons, progressionTheta, sum_filter]
  simp [weight]

theorem pi_sum (q a X : ℕ) :
    (progressionPi q a X : ℝ) = ∑ p ∈ Icc 0 X, (log p)⁻¹ * weight q a p := by
  rw [progressionPi, card_eq_sum_ones, sum_filter]
  push_cast
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime ∧ p % q = a % q
  · have hl : log p ≠ 0 := (log_pos (by exact_mod_cast hp.1.one_lt)).ne'
    simp [weight, hp, hl]
  simp [weight, hp]

theorem inv_log_diff {t : ℝ} (ht : 2 ≤ t) :
    DifferentiableAt ℝ (fun u : ℝ => (log u)⁻¹) t := by
  have ht' : t ≠ 0 := by linarith
  have hlog : log t ≠ 0 := (log_pos (by linarith)).ne'
  fun_prop

theorem inv_log_int (x : ℝ) :
    IntegrableOn (deriv (fun u : ℝ => (log u)⁻¹)) (Set.Icc 2 x) := by
  refine ContinuousOn.integrableOn_Icc fun t ht => ContinuousWithinAt.congr ?_
    (fun _ _ => deriv_inv_log_apply) deriv_inv_log_apply
  have ht' : t ≠ 0 := by linarith [ht.1]
  have hlog : log t ^ 2 ≠ 0 := pow_ne_zero _ (log_pos (by linarith [ht.1])).ne'
  exact ContinuousAt.continuousWithinAt (by fun_prop)

/-- Abel summation starting at 2, retaining the weight of 2 when present. -/
theorem pi_identity (q a : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    (progressionPi q a ⌊x⌋₊ : ℝ) =
      (log x)⁻¹ * progressionTheta q a ⌊x⌋₊ -
      ∫ t in 2..x, deriv (fun u : ℝ => (log u)⁻¹) t * progressionTheta q a ⌊t⌋₊ := by
  rw [pi_sum, sum_mul_eq_sub_integral_mul₁ (weight q a) (f := fun t => (log t)⁻¹)
    (by simp [weight]) (by simp [weight]) _ (fun _ ht => inv_log_diff ht.1) (inv_log_int x),
    ← intervalIntegral.integral_of_le hx]
  simp_rw [theta_sum]

theorem li_identity {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in 2..x, 1 / log t) = (log x)⁻¹ * x - (log 2)⁻¹ * 2 -
      ∫ t in 2..x, deriv (fun u : ℝ => (log u)⁻¹) t * t := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 2) (b := x) (u := fun t => (log t)⁻¹) (u' := deriv (fun t => (log t)⁻¹))
    (v := fun t => t) (v' := fun _ => 1)
    (fun _ ht => (inv_log_diff ((Set.uIcc_of_le hx) ▸ ht : _ ∈ Set.Icc (2 : ℝ) x).1).hasDerivAt)
    (fun t _ => hasDerivAt_id' t) ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      (inv_log_int x)) intervalIntegrable_const
  simpa only [one_div, mul_one] using h

/-- The `li` integral is based at 2, so its lower boundary contributes explicitly. -/
theorem error_identity (q a : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    (progressionPi q a ⌊x⌋₊ : ℝ) - (∫ t in 2..x, 1 / log t) / q.totient =
      (progressionTheta q a ⌊x⌋₊ - x / q.totient) / log x + 2 / log 2 / q.totient -
      ∫ t in 2..x, deriv (fun u : ℝ => (log u)⁻¹) t *
        (progressionTheta q a ⌊t⌋₊ - t / q.totient) := by
  have hd := (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr (inv_log_int x)
  have hθ := integrableOn_mul_sum_Icc (weight q a) (m := 0) zero_le_two (inv_log_int x)
  simp_rw [theta_sum] at hθ
  have hθ' := (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr hθ
  have hid := hd.mul_continuousOn (g := fun t => t) continuousOn_id
  rw [pi_identity q a hx, li_identity hx]
  simp_rw [mul_sub, ← mul_div_assoc]
  rw [intervalIntegral.integral_sub hθ' (hid.div_const _), intervalIntegral.integral_div]
  simp only [div_eq_mul_inv]
  ring

end PrimeAbel
end
end GRHPillars
