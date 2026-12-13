import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Lemmas

open Polynomial
noncomputable section
namespace Slot
variable {R : Type*} [CommRing R]

def lift3 (a : R[X]) := a.comp (X ^ 3)
def form (a b c : R[X]) := lift3 a + X * lift3 b + X ^ 2 * lift3 c
def D (b c : R[X]) := lift3 b - X * lift3 c
def P (b c : R[X]) := b ^ 3 - X * c ^ 3
def K (a g b c : R[X]) := a * c - g * b ^ 2
def V (a g b c : R[X]) := a * b - X * g * c ^ 2

variable (a g b c : R[X])

theorem syzygy : c * V a g b c - g * P b c = b * K a g b c := by
  unfold V P K
  ring

theorem bilinearSlots (h i j d e : R[X]) :
    form h i j - form a b c * form g d e =
    form (h - (a*g + X*(b*e+c*d))) (i - (a*d+b*g+X*c*e)) (j - (a*e+b*d+c*g)) := by
  simp only [form, lift3, sub_comp, add_comp, mul_comp, X_comp]
  ring

variable [CharP R 3]

theorem three : (3 : R[X]) = 0 := by simpa using CharP.cast_eq_zero R[X] 3

theorem derivativeLift : derivative (lift3 a) = 0 := by
  simp [lift3, derivative_comp, derivative_pow, map_ofNat, three]

theorem derivativeForm : derivative (form a b c) = D b c := by
  simp only [form, D, map_add, derivative_mul, derivativeLift, derivative_X, derivative_pow,
    Nat.cast_ofNat, mul_zero, add_zero, zero_add, one_mul, mul_one, map_ofNat]
  linear_combination X * lift3 c * (three (R := R))

theorem completion :
    lift3 c * form a (g*b) (g*c) = lift3 (K a g b c) + lift3 g * D b c ^ 2 := by
  simp only [form, K, D, lift3, sub_comp, mul_comp, pow_comp]
  linear_combination X * g.comp (X^3) * b.comp (X^3) * c.comp (X^3) * (three (R := R))

theorem derivativeP : derivative (P b c) = -c ^ 3 := by
  simp [P, derivative_mul, derivative_pow, map_ofNat, three]

theorem exactP : derivative (X * b^3 + X^2 * c^3) = P b c := by
  simp [derivative_mul, derivative_pow, map_ofNat, three, P]
  linear_combination X * c^3 * (three (R := R))

theorem coprimeP (h : IsCoprime b c) : IsCoprime (P b c) (derivative (P b c)) := by
  rw [derivativeP]
  obtain ⟨s,t,ht⟩ : IsCoprime (b^3) (c^3) := h.pow
  refine ⟨s, -(t+s*X), ?_⟩
  unfold P
  linear_combination ht

theorem separableSlots (i j d e : R[X]) :
    P (i - (a*d+b*g+X*c*e)) (j - (a*e+b*d+c*g)) =
    P i j - a^3 * P d e - g^3 * P b c + X*(b^3*d^3-X^2*c^3*e^3) := by
  simp only [P, sub_pow_char, add_pow_char, mul_pow]
  ring

theorem squarefreeP (h : IsCoprime b c) : Squarefree (P b c) :=
  ((separable_def _).mpr (coprimeP b c h)).squarefree

end Slot
