import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Char5.QuinticWronskian

open Polynomial
variable {k : Type*} [CommRing k]

noncomputable def wr (b y : k[X]) := b * derivative y - derivative b * y

theorem fifth_constant [CharP k 5] (z : k[X]) : derivative (z ^ 5) = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero k 5, map_zero, zero_mul, zero_mul]

theorem invariant [CharP k 5] (b y z : k[X]) (l : k) :
    wr b (y + C l * b * z ^ 5) = wr b y := by
  simp only [wr, derivative_add, derivative_mul, derivative_C, fifth_constant]
  ring

theorem selected [CharP k 5] (e d p y z : k[X]) (l : k) :
    wr (e*d) ((y + C l * e * d * p^4 * z^5) * p) = wr (e*d) (y*p) := by
  rw [show (y + C l * e * d * p^4 * z^5) * p = y*p + C l * (e*d) * (p*z)^5 by ring]
  exact invariant _ _ _ _

theorem common_row (a c e j h b : k[X]) (l : k)
    (hrow : j*c = C l * e*a + h) :
    j * (c + C l * e*b) = C l * e * (a + j*b) + h := by
  rw [mul_add, hrow]
  ring

theorem frobenius_kernel [CharP k 5] (b y z i : k[X]) (hi : derivative i = 0) :
    wr b (y + b*i*z^5) = wr b y := by
  simp only [wr, derivative_add, derivative_mul, fifth_constant, hi]
  ring

theorem fifth_quotient [CharP k 5] (b y z q : k[X]) :
    wr b (q^5*y + b*z^5) = q^5 * wr b y := by
  simp only [wr, derivative_add, derivative_mul, fifth_constant]
  ring

theorem fourth_reduction [CharP k 5] (b y p : k[X]) :
    wr (b*p^4) y = p^3 * wr b (y*p) := by
  have hz : (5 : k[X]) = 0 := by
    have hp := congrArg (C : k →+* k[X]) (CharP.cast_eq_zero k 5)
    rw [map_natCast, map_zero] at hp
    exact hp
  simp only [wr, derivative_mul, derivative_pow, C_eq_natCast, Nat.reduceSub]
  calc
    _ = p^3 * (b * (derivative y * p + y * derivative p) - derivative b * (y*p)) -
        5 * b * p^3 * derivative p * y := by ring
    _ = _ := by rw [hz, zero_mul, zero_mul, zero_mul, zero_mul, sub_zero]

theorem pencil (b f g w t : k[X]) :
    wr (b+g*t) (f+w*t) =
      wr b f + (wr b w + wr g f)*t + wr g w*t^2 + (b*w-g*f)*derivative t := by
  simp only [wr, derivative_add, derivative_mul]
  ring

theorem signed_pencil (a c e j d p t h : k[X]) (l : k)
    (hrow : j*c = C l * e*a + h) :
    wr ((e+j*t)*d) ((c+C l*a*t)*p) =
      wr (e*d) (c*p) + (wr (e*d) (C l*a*p) + wr (j*d) (c*p))*t +
      wr (j*d) (C l*a*p)*t^2 - d*p*h*derivative t := by
  rw [show (e+j*t)*d = e*d+j*d*t by ring,
      show (c+C l*a*t)*p = c*p+C l*a*p*t by ring, pencil]
  have he : e*d*(C l*a*p)-j*d*(c*p) = -(d*p*h) := by
    rw [show j*d*(c*p) = j*c*(d*p) by ring, hrow]
    ring
  rw [he]
  ring

end ExactOddAsymptotic.Char5.QuinticWronskian
