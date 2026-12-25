import PoissonMaster.Hermite

/-! Polynomial Stein identity and exact pairing for the standard normal law. -/
namespace PoissonMaster
namespace Gaussian
open ProbabilityTheory MeasureTheory Polynomial
noncomputable section
set_option maxHeartbeats 600000

theorem integrable_pol (p : ℝ[X]) : Integrable (fun x => p.eval x) standard := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | monomial n a =>
    have h : Integrable (fun x : ℝ => id x ^ n) standard :=
      integrable_pow_of_mem_interior_integrableExpSet (by simp [standard]) n
    simpa only [eval_monomial, id_eq] using h.const_mul a

def avg (p : ℝ[X]) : ℝ := ∫ x, p.eval x ∂standard

theorem avg_add (p q : ℝ[X]) : avg (p+q) = avg p + avg q := by
  simp only [avg,eval_add,integral_add (integrable_pol p) (integrable_pol q)]

theorem avg_sub (p q : ℝ[X]) : avg (p-q) = avg p - avg q := by
  simp only [avg,eval_sub,integral_sub (integrable_pol p) (integrable_pol q)]

theorem avg_scale (a : ℝ) (p : ℝ[X]) : avg (C a*p) = a * avg p := by
  simp only [avg,eval_mul,eval_C,integral_const_mul]

theorem stein (p : ℝ[X]) : avg (X*p) = avg (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, avg_add, hp, hq, map_add, avg_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, derivative_C_mul_X_pow, mul_left_comm, avg_scale,
      avg_scale, ← pow_succ', avg, avg]
    cases n with
    | zero =>
      have h : (∫ x : ℝ, x ∂standard) = 0 := integral_id_gaussianReal
      simp [h]
    | succ n =>
      simp only [eval_pow,eval_X,Nat.add_sub_cancel,raw_recur,Nat.cast_add,Nat.cast_one]
      ring

theorem adjoint (n : ℕ) (p : ℝ[X]) :
    avg (pol (n+1)*p) = avg (pol n * derivative p) := by
  rw [pol_next,sub_mul,avg_sub,mul_assoc,stein,derivative_mul,avg_add,add_sub_cancel_left]

theorem avg_pos_degree (n : ℕ) : avg (pol (n+1)) = 0 := by
  simpa [avg] using adjoint n 1

theorem pairing_pol (n m : ℕ) :
    avg (pol n * pol m) = if n=m then (n.factorial:ℝ) else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp [pol_zero,avg,standard]
    | succ m => simp [pol_zero,avg_pos_degree]
  | succ n ih =>
    cases m with
    | zero => simp [pol_zero,avg_pos_degree]
    | succ m =>
      rw [adjoint, lowering, mul_left_comm, avg_scale, ih, Nat.factorial_succ]
      by_cases h : n = m
      · simp [h]
      · simp [h]

theorem pairing (n m : ℕ) :
    (∫ x, He n x * He m x ∂standard) = if n=m then (n.factorial:ℝ) else 0 := by
  simpa only [avg,He,eval_mul] using pairing_pol n m

theorem integrable_pair (n m : ℕ) : Integrable (fun x => He n x * He m x) standard := by
  simpa only [He,eval_mul] using integrable_pol (pol n * pol m)

end
end Gaussian
end PoissonMaster
