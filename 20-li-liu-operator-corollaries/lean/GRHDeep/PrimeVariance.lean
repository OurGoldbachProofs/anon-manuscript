module

public import GRHDeep.SelbergVariance

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open GRHPillars MeasureTheory Set Filter
open scoped Classical

open Chebyshev Local

namespace Local

lemma powers_mono : Monotone (fun x => psi x - theta x) := by
  intro x y h
  change psi x - theta x ≤ psi y - theta y
  rw [psi_sub_theta_eq_sum_not_prime,psi_sub_theta_eq_sum_not_prime]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc le_rfl (Nat.floor_mono h)))
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

/-- For a monotone cumulative error of mass M the squared increments have
integral at most h M². This keeps the window length on the prime powers. -/
lemma monotone_energy {f : ℝ → ℝ} (hf : Monotone f) {a b h : ℝ}
    (hab : a ≤ b) (hh : 0 ≤ h) :
    (∫ x in a..b, (f (x+h) - f x)^2) ≤ h * (f (b+h)-f a)^2 := by
  have hi : IntervalIntegrable (fun x => (f (x+h) - f x)^2) volume a b := by
    simpa only [sub_zero] using square_int hf hab h 0
  have hm := hf.monotoneOn (Icc a (b+h))
  have hp := sub_nonneg.mpr (hf (by linarith : a ≤ b+h))
  refine (intervalIntegral.integral_mono_on hab hi
    ((mono_shift_int hab hh hm).const_mul (f (b+h)-f a)) ?_).trans ?_
  · intro x hx
    rw [sq]
    exact mul_le_mul_of_nonneg_right (sub_le_sub (hf (by linarith [hx.2])) (hf hx.1))
      (sub_nonneg.mpr (hf (by linarith)))
  rw [intervalIntegral.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (mono_shift hab hh hm) hp).trans_eq (by ring)

lemma powers_energy {X h : ℝ} (hX : 4 ≤ X) (hh : 1 ≤ h) (hu : h ≤ X) :
    (∫ x in X..2*X, ((psi (x+h) - theta (x+h)) - (psi x - theta x))^2) ≤
      12*h*X*Real.log (3*X)^2 := by
  have hx : 0 < X := by linarith
  have hh0 : 0 ≤ h := by linarith
  have hp := powers_mono (show X ≤ 2*X+h by linarith)
  have hb : psi (2*X+h) - theta (2*X+h) - (psi X - theta X) ≤
      2 * Real.sqrt (3*X) * Real.log (3*X) := by
    refine ((sub_le_self _ (sub_nonneg.mpr (theta_le_psi X))).trans
      (psi_sub_theta_le (by linarith : 1 ≤ 2*X+h))).trans ?_
    have : 0 ≤ Real.log (2*X+h) := Real.log_nonneg (by linarith)
    gcongr <;> linarith
  refine (monotone_energy powers_mono (by linarith) hh0).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hp) hb 2) hh0).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  ring

end Local

/-- Same scale of variance for prime weights only. -/
theorem selberg_prime_variance (hg : PrimitiveGRH) (X h : ℝ) (hX : 4 ≤ X)
    (hh : 1 ≤ h) (hu : h ≤ X) :
    (∫ x in X..2*X, (theta (x+h) - theta x - h)^2) ≤
      10^42 * h * X * Real.log (3*X)^2 := by
  have ha : 0 < X := by linarith
  have h₀ : 0 < h := by linarith
  have hab : X ≤ 2*X := by linarith
  have hi := (square_int psi_mono hab h h).const_mul 2
  have hp : IntervalIntegrable (fun x => ((psi (x+h)-theta (x+h)) - (psi x-theta x))^2)
      volume X (2*X) := by simpa only [sub_zero] using square_int powers_mono hab h 0
  refine (intervalIntegral.integral_mono_on hab (square_int theta_mono hab h h)
    (hi.add (hp.const_mul 2)) (fun x _ => ?_)).trans ?_
  · nlinarith only [sq_nonneg (2*(psi (x+h)-psi x-h) - (theta (x+h)-theta x-h))]
  rw [intervalIntegral.integral_add hi (hp.const_mul 2), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  linarith only [selberg_variance hg X h hX hh hu, powers_energy hX hh hu,
    show 0 ≤ h*X*Real.log (3*X)^2 by positivity]

end
end GRHDeep
