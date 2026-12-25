import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace TwistCompatibility.Elliptic.Mixed.Dyadic

open Padic

theorem vtwo : valuation (2 : ℚ_[2]) = 1 := by
  simpa only [Nat.cast_ofNat] using (valuation_p (p := 2))

theorem vneg (x : ℚ_[2]) : valuation (-x) = valuation x := by
  have e := congrArg valuation (show (-x)^2 = x^2 by ring)
  rw [valuation_pow,valuation_pow] at e
  norm_num at e
  omega

theorem vadd (a b : ℚ_[2]) (ha : a ≠ 0) (hb : b ≠ 0) (h : valuation a ≠ valuation b) :
    a+b ≠ 0 ∧ valuation (a+b) = min (valuation a) (valuation b) := by
  have hs : a+b ≠ 0 := by
    intro hz
    exact h (by rw [eq_neg_of_add_eq_zero_left hz,vneg])
  have e := le_valuation_add hs
  have f := le_valuation_add (show (a+b) + -b ≠ 0 by simpa)
  have g := le_valuation_add (show (a+b) + -a ≠ 0 by simpa)
  rw [add_neg_cancel_right,vneg] at f
  rw [add_right_comm,add_neg_cancel,zero_add,vneg] at g
  exact ⟨hs,by omega⟩

theorem pair (u v : ℚ_[2]) (e : u^2-v^2 = -2) :
    valuation u = valuation v ∧ valuation u < 0 ∧ u ≠ 0 ∧ v ≠ 0 := by
  have ht : (2 : ℚ_[2]) ≠ 0 := by norm_num
  have eq : (u+v)*(u-v) = -2 := by linear_combination e
  have hu := left_ne_zero_of_mul (show (u+v)*(u-v) ≠ 0 by rw [eq]; exact neg_ne_zero.mpr ht)
  have hv := right_ne_zero_of_mul (show (u+v)*(u-v) ≠ 0 by rw [eq]; exact neg_ne_zero.mpr ht)
  have h := congrArg valuation eq
  rw [valuation_mul hu hv,vneg,vtwo] at h
  obtain ⟨nu,eu⟩ := vadd _ _ hu hv (by omega)
  obtain ⟨nv,ev⟩ := vadd _ _ hu (neg_ne_zero.mpr hv) (by rw [vneg]; omega)
  rw [show u+v+(u-v) = 2*u by ring] at nu eu
  rw [show u+v+ -(u-v) = 2*v by ring] at nv ev
  have a := right_ne_zero_of_mul nu
  have b := right_ne_zero_of_mul nv
  rw [valuation_mul ht a,vtwo] at eu
  rw [valuation_mul ht b,vtwo,vneg] at ev
  exact ⟨by omega,by omega,a,b⟩

theorem odd_negative (x u v : ℚ_[2]) (e : u^2-v^2 = -2) (hx : x = -2*u*v) :
    x ≠ 0 ∧ valuation x < 0 ∧ valuation x = 1 + 2 * valuation u := by
  obtain ⟨hev,hneg,hu,hv⟩ := pair u v e
  have ht : (-2 : ℚ_[2]) ≠ 0 := by norm_num
  rw [hx,valuation_mul (mul_ne_zero ht hu) hv,valuation_mul ht hu,vneg,vtwo]
  exact ⟨mul_ne_zero (mul_ne_zero ht hu) hv,by omega,by omega⟩

/-- If the Gaussian Kummer class were i, comparison of real and imaginary
parts would supply u,v. The two sides of the curve equation then have
valuation of opposite parity. -/
theorem exclude_i (x y u v : ℚ_[2]) (point : y^2 = x^3 + 4*x)
    (e : u^2-v^2 = -2) (hx : x = -2*u*v) : False := by
  obtain ⟨hn,hneg,hodd⟩ := odd_negative x u v e hx
  have hfour : valuation (4 : ℚ_[2]) = 2 := by
    rw [show (4 : ℚ_[2]) = 2^2 by norm_num,valuation_pow,vtwo]
    norm_num
  have a := vadd (x^2) 4 (pow_ne_zero _ hn) (by norm_num) (by
    rw [valuation_pow,hfour]
    norm_num
    omega)
  rw [valuation_pow,hfour] at a
  have b := congrArg valuation (show y^2 = x * (x^2 + 4) by linear_combination point)
  rw [valuation_pow, valuation_mul hn a.1, a.2] at b
  norm_num at b
  omega

end TwistCompatibility.Elliptic.Mixed.Dyadic
