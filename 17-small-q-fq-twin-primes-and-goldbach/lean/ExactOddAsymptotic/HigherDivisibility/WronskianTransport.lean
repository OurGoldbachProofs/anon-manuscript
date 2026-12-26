import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.HigherDivisibility

open Polynomial
variable {K : Type*} [Field K]

noncomputable def bracket (D U : K[X]) := D * derivative U - derivative D * U

theorem change_denominator (D F U : K[X]) :
    bracket (D*F) U = F * bracket D U - D * U * derivative F := by
  unfold bracket
  rw [derivative_mul]
  ring

theorem change_numerator (D U F : K[X]) :
    bracket D (U*F) = F * bracket D U + D * U * derivative F := by
  unfold bracket
  rw [derivative_mul]
  ring

theorem mixed_pencil (E J C A D P t : K[X]) :
    bracket ((E+J*t)*D) ((C+A*t)*P) =
      bracket (E*D) (C*P) + (bracket (E*D) (A*P) + bracket (J*D) (C*P))*t +
      bracket (J*D) (A*P)*t^2 - D*P*(J*C-E*A)*derivative t := by
  unfold bracket
  simp only [derivative_mul, map_add]
  ring

variable (p : ℕ) [CharP K p]

theorem constancy (f : K[X]) : derivative (f^p) = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero K p, map_zero, zero_mul, zero_mul]

theorem transport (D L f Q : K[X]) :
    bracket D (Q^p * L + D * f^p) = Q^p * bracket D L := by
  unfold bracket
  rw [map_add, derivative_mul, derivative_mul, constancy p, constancy p]
  ring

theorem successive_transport (D L f g Q R : K[X]) :
    bracket D (Q^p * (R^p * L + D * f^p) + D * g^p) =
      (Q*R)^p * bracket D L := by
  rw [transport p, transport p, mul_pow, mul_assoc]

theorem change_representative (D F L g : K[X]) :
    bracket (D*F) (L+D*g^p) - bracket (D*F) L =
      -(D^2 * derivative F * g^p) := by
  unfold bracket
  rw [map_add, derivative_mul, derivative_mul, constancy p]
  ring

theorem direction (D P U z : K[X]) (hp : 1 ≤ p) :
    bracket D ((U + D * P^(p-1) * z^p)*P) = bracket D (U*P) := by
  have h : P^(p-1)*P = P^p := by rw [← pow_succ, Nat.sub_add_cancel hp]
  have e : (U+D*P^(p-1)*z^p)*P = 1^p * (U*P) + D * (P*z)^p := by
    rw [mul_pow, ← h, one_pow]
    ring
  rw [e, transport p, one_pow, one_mul]

theorem pellet (D P U : K[X]) (hp : 2 ≤ p) :
    bracket (D * P^(p-1)) U = P^(p-2) * bracket D (U*P) := by
  have hs : p-1+1 = p := Nat.sub_add_cancel (by omega)
  have h : ((p-1 : ℕ) : K) + 1 = 0 := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, hs, CharP.cast_eq_zero K p]
  have e : P^(p-1) = P^(p-2)*P := by
    rw [← pow_succ, show p-2+1=p-1 by omega]
  rw [change_denominator, change_numerator, derivative_pow, eq_neg_of_add_eq_zero_left h,
      map_neg, map_one, show p-1-1=p-2 by omega, e]
  ring

theorem lower_jets (hp : p.Prime) (f : K[X]) {i : ℕ} (hi : 0<i) (hlt : i<p) :
    hasseDeriv i (f^p) = 0 := by
  have hf : (i.factorial : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p, hp.dvd_factorial]
    exact Nat.not_le.mpr hlt
  have hz : (derivative (R := K))^[i] (f^p) = 0 := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [hr, Function.iterate_succ_apply, constancy p]
    exact Function.iterate_fixed (map_zero derivative) r
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, nsmul_eq_mul, ← C_eq_natCast] at hz
  exact (mul_eq_zero.mp hz).resolve_left
    (fun h => hf (Polynomial.C_injective (h.trans (map_zero Polynomial.C).symm)))

end ExactOddAsymptotic.HigherDivisibility
