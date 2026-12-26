import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ModularTorus.EqualityPencil

section Ring
variable {K : Type} [CommRing K]

def test (x y z : K) : K :=
  (1+x)*(1+y)*(1+z)*((1-x)*(1-y)*(1-z)+8*x*y*z)

theorem small_det (t : K) : (1+2*t)*1 - (-t)*t = (1+t)^2 := by ring

theorem small_adjugate (t u : K) (h : u*(1+t) = t) :
    (u-u^2)*(1+t)^2 = t ∧ u^2*(1+t)^2 = t^2 ∧
      (-u-u^2)*(1+t)^2 = -t*(1+2*t) := by
  have he : u^2*(1+t)^2 = t^2 := by rw [← mul_pow, h]
  have hj : u*(1+t)^2 = t*(1+t) := by rw [sq, ← mul_assoc, h]
  exact ⟨by rw [sub_mul, hj, he]; ring, he, by rw [sub_mul, neg_mul, hj, he]; ring⟩

theorem reduced_det (a b c : K) :
    let s := a + b + c
    let v := a^2 + b^2 + c^2
    (1-s)*(1-s-2*v)-s*(-s+2*v) =
      (1-2*a)*(1-2*b)*(1-2*c)+8*a*b*c := by
  dsimp
  ring

theorem clear_factors (x y z a b c : K)
    (ha : a*(1+x) = x) (hb : b*(1+y) = y) (hc : c*(1+z) = z) :
    (1+x)^2*(1+y)^2*(1+z)^2*((1-2*a)*(1-2*b)*(1-2*c)+8*a*b*c) = test x y z := by
  have f (u t : K) (h : u*(1+t) = t) : (1-2*u)*(1+t) = 1-t := by
    rw [sub_mul, one_mul, mul_assoc, h]
    ring
  calc
    _ = (1+x)*(1+y)*(1+z)*(((1-2*a)*(1+x))*((1-2*b)*(1+y))*((1-2*c)*(1+z)) +
         8*(a*(1+x))*(b*(1+y))*(c*(1+z))) := by ring
    _ = test x y z := by rw [f a x ha, f b y hb, f c z hc, ha, hb, hc]; rfl

theorem hyperbolic_extension (t u : K) (h : 2*u = 1) :
    ((1-t)*u)^2 - ((1+t)*u)^2 + t = 0 := by
  calc
    _ = t - t*(2*u)^2 := by ring
    _ = 0 := by rw [h, one_pow, mul_one, sub_self]
end Ring

variable {K : Type} [Field K]

def allowed (x : K) : Prop := x = 0 ∨ x = 1 ∨ x = -1

theorem equality_test (odd : (2 : K) ≠ 0) (x y z : K)
    (hx : allowed x) (hy : allowed y) (hz : allowed z) :
    test x y z ≠ 0 ↔ (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 1 ∧ y = 1 ∧ z = 1) := by
  have h8 : (8 : K) ≠ 0 := by
    rw [show (8 : K) = 2^3 by ring]
    exact pow_ne_zero 3 odd
  have hn : (-1 : K) ≠ 1 := by
    intro h
    apply odd
    calc
      (2 : K) = 1+1 := by ring
      _ = -1+1 := congrArg (· + (1 : K)) h.symm
      _ = 0 := neg_add_cancel _
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    rcases hz with rfl|rfl|rfl <;>
    simp [test, hn, one_add_one_eq_two, odd, h8]

theorem join_test (x y : K) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    1-x-y ≠ 0 ↔ x = y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp

theorem chain_arity (h : ℕ) (hh : 3 ≤ h) :
    3*(h-2) = h + 2*(h-3) := by omega

end ModularTorus.EqualityPencil
