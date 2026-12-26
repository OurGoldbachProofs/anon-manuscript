import AlgebraicLifting.HStar.ExampleCube

/-! Eulerian numbers indexed by the number of descents, via the
usual two-term recurrence. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar

open Ehrhart MixedVolume Finset Polynomial

def eulerian (m : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun k => if k = 0 then 1 else 0)
    (fun i previous k => Nat.casesOn (motive := fun _ => ℕ) k 1
      (fun j => (j+2) * previous (j+1) + (i-j) * previous j)) m

theorem eulerian_initial (k : ℕ) : eulerian 0 k = if k = 0 then 1 else 0 := rfl

theorem eulerian_first (m : ℕ) : eulerian (m+1) 0 = 1 := rfl

theorem eulerian_step (m k : ℕ) :
    eulerian (m+1) (k+1) = (k+2) * eulerian m (k+1) + (m-k) * eulerian m k := rfl

theorem powerSum_step (m : ℕ) :
    powerSum (m+1) = powerSum m + PowerSeries.X * PowerSeries.derivative (powerSum m) := by
  ext k
  cases k with
  | zero => simp [powerSum]
  | succ k =>
    rw [map_add,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative]
    simp only [powerSum,PowerSeries.coeff_mk,Nat.cast_succ,pow_succ]
    ring

theorem cube_recursion (m : ℕ) :
    hStar (cube (m+1)) = hStar (cube m) + X *
      (m • hStar (cube m) + (1-X) * derivative (hStar (cube m))) := by
  have H := congrArg PowerSeries.derivative (cube_series m)
  rw [Derivation.leibniz,Derivation.leibniz_pow,map_sub,PowerSeries.derivative_one,
    PowerSeries.derivative_X,Nat.add_sub_cancel,PowerSeries.derivative_coe] at H
  simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_succ] at H
  apply Polynomial.coe_injective
  rw [Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_add,Polynomial.coe_mul,
    Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_X,← cube_series (m+1),← H,
    nsmul_eq_mul,Polynomial.coe_mul,show (↑(m : ℝ[X]) : PowerSeries ℝ) = m from
      map_natCast Polynomial.coeToPowerSeries.ringHom m,← cube_series m,powerSum_step]
  ring

theorem cube_step_coeff (m k : ℕ) :
    (hStar (cube (m+1))).coeff (k+1) =
      ((k:ℝ)+2) * (hStar (cube m)).coeff (k+1) +
      ((m:ℝ)-k) * (hStar (cube m)).coeff k := by
  rw [cube_recursion,coeff_add,coeff_X_mul,coeff_add,nsmul_eq_mul,
    ← map_natCast (Polynomial.C : ℝ →+* ℝ[X]) m,coeff_C_mul,sub_mul,
    one_mul,coeff_sub,coeff_derivative]
  cases k with
  | zero => rw [coeff_X_mul_zero,Nat.cast_zero]; ring
  | succ k => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]; ring

theorem cube_eulerian (m k : ℕ) : (hStar (cube m)).coeff k = (eulerian m k : ℝ) := by
  induction m generalizing k with
  | zero =>
    by_cases hk : k = 0
    · subst k
      rw [coeff_zero (cube_hull 0) ⟨0,le_refl _,zero_le_one⟩]
      rw [eulerian_initial, ite_eq_left rfl, Nat.cast_one]
    have hd := degree (cube 0)
    rw [cube_dim] at hd
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    rw [eulerian_initial, ite_eq_right hk, Nat.cast_zero]
  | succ m ih =>
    cases k with
    | zero =>
      rw [coeff_zero (cube_hull _) ⟨0,le_refl _,zero_le_one⟩]
      rw [eulerian_first, Nat.cast_one]
    | succ k =>
      rw [cube_step_coeff,eulerian_step,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_two,
        Nat.cast_mul,ih (k+1)]
      by_cases hk : k ≤ m
      · rw [Nat.cast_sub hk,ih]
      have hd := degree (cube m)
      rw [cube_dim] at hd
      rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (not_le.mp hk)),
        Nat.sub_eq_zero_of_le (not_le.mp hk).le,Nat.cast_zero,zero_mul,mul_zero]

end AlgebraicLifting.HStar
