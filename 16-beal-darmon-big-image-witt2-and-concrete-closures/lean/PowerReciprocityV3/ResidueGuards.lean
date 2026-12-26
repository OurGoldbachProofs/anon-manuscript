import PowerReciprocityV3.SplitNorms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BinaryNorm
open QuadraticAlgebra

variable {p : ℕ} [Fact p.Prime]

theorem ratio {b : ℤ} {u : Order b} (h : IsCoprime u.re u.im)
    (hd : (p : ℤ) ∣ u.norm) :
    ∃ t : ZMod p, t ^ 2 + (b : ZMod p) * t + 1 = 0 := by
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  rw [norm_def] at he
  push_cast at he
  have hi : (u.im : ZMod p) ≠ 0 := by
    intro hi
    rw [hi, mul_zero, mul_zero, add_zero, sub_zero, ← sq] at he
    have hc := h.intCast (R := ZMod p)
    rw [hi, sq_eq_zero_iff.mp he] at hc
    exact not_isCoprime_zero_zero hc
  refine ⟨(u.re : ZMod p) / u.im, ?_⟩
  field_simp
  linear_combination he

theorem minusOne {r k : ℕ} (hk : 0 < k) (he : p - 1 = k * r) (hr : r % 2 = 1)
    (hp : 2 < p) (x : ZMod p) : x ^ k ≠ -1 := by
  intro hx
  have hz : x ≠ 0 := by
    intro hz
    rw [hz, zero_pow hk.ne'] at hx
    exact neg_ne_zero.mpr one_ne_zero hx.symm
  have h := ZMod.pow_card_sub_one_eq_one hz
  rw [he, pow_mul, hx, show r = 2 * (r / 2) + 1 by omega, pow_succ, pow_mul,
    neg_sq, one_pow, one_pow, one_mul] at h
  have h₂ : (↑(2 : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination -h
  exact (Nat.not_dvd_of_pos_of_lt (by decide) hp) ((ZMod.natCast_eq_zero_iff _ _).mp h₂)

theorem gaussianInert (hp : p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 43) {u : Order 0}
    (h : IsCoprime u.re u.im) : ¬(p : ℤ) ∣ u.norm := by
  intro hd
  obtain ⟨x, hx⟩ := ratio (p := p) h hd
  have hn := minusOne (p := p) (r := p / 2) (k := 2) (by decide)
    (by omega) (by omega) (by omega) x
  simp only [Int.cast_zero, zero_mul, add_zero] at hx
  exact hn (eq_neg_of_add_eq_zero_left hx)

theorem eisensteinInert (hp : p = 5 ∨ p = 17 ∨ p = 41) {u : Order (-1)}
    (h : IsCoprime u.re u.im) : ¬(p : ℤ) ∣ u.norm := by
  intro hd
  obtain ⟨x, hx⟩ := ratio (p := p) h hd
  push_cast at hx
  have e : (-x) ^ 3 = 1 := by linear_combination (-x - 1) * hx
  have eq : (-x) ^ 2 = -x := calc
    _ = (-x) ^ (3 * (p / 3) + 2) := by rw [pow_add, pow_mul, e, one_pow, one_mul]
    _ = (-x) ^ p := by rw [show 3 * (p / 3) + 2 = p by omega]
    _ = -x := ZMod.pow_card _
  rw [pow_succ, eq, ← sq, eq] at e
  have h₃ : (↑(3 : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination hx + (x - 2) * e
  exact (Nat.not_dvd_of_pos_of_lt (by decide) (show 3 < p by omega))
    ((ZMod.natCast_eq_zero_iff _ _).mp h₃)

theorem quarticGuard (hp : p = 5 ∨ p = 37)
    {x y : ZMod p} (hy : y ≠ 0) : x ^ 4 + y ^ 4 ≠ 0 := by
  intro e
  apply minusOne (p := p) (r := p / 4) (k := 4) (by decide)
    (by omega) (by omega) (by omega) (x / y)
  rw [div_pow, div_eq_iff (pow_ne_zero 4 hy), neg_one_mul]
  exact eq_neg_of_add_eq_zero_left e

theorem quarticException : (3 : ZMod 41) ^ 4 + 1 ^ 4 = 0 := by decide +kernel

theorem quarticRoots (z : ZMod 41) :
    z ^ 4 = -1 ↔ z = 3 ∨ z = 14 ∨ z = 27 ∨ z = 38 := by
  revert z
  decide +kernel

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

theorem sameSign41 {x y : ZMod 41} (hy : y ≠ 0) :
    x^4 + y^4 = 0 ↔ x/y = 3 ∨ x/y = 14 ∨ x/y = 27 ∨ x/y = 38 := by
  rw [← quarticRoots, div_pow, div_eq_iff (pow_ne_zero 4 hy), neg_one_mul,
      eq_neg_iff_add_eq_zero]

theorem primitive41 : (3:ℕ)^4 + 1^4 = 41 * 2 := by decide

#print axioms quarticRoots
#print axioms sameSign41
#print axioms primitive41

#print axioms ratio
#print axioms minusOne
#print axioms gaussianInert
#print axioms eisensteinInert
#print axioms quarticGuard
#print axioms quarticException

theorem oddCoefficient41 (x y z : ZMod 16)
    (h : x^4 + y^4 = 41*z^4 ∨ x^4 + y^4 = 41^3*z^4) :
    x^4 = 0 ∧ y^4 = 0 ∧ z^4 = 0 := by
  have h4 : ∀ a : ZMod 16, a^4 = 0 ∨ a^4 = 1 := by decide +kernel
  rcases h4 x with hx | hx <;> rcases h4 y with hy | hy <;>
    rcases h4 z with hz | hz <;> rw [hx,hy,hz] at h ⊢ <;> revert h <;> decide +kernel

theorem squareCoefficient41 (x y : ZMod 29) : x^4 + y^4 ≠ 41^2 := by
  revert x y
  decide +kernel

#print axioms oddCoefficient41
#print axioms squareCoefficient41
end BinaryNorm
