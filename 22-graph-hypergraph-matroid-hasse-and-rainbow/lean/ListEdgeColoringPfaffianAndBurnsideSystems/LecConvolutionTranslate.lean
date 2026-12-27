import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Convolution

variable {A R : Type} [AddCommGroup A] [CommRing R]

/-- A left translation acting on column vectors by evaluation at x+a. -/
def translate (R : Type) [CommRing R] [DecidableEq A] (a : A) : Matrix A A R :=
  Matrix.of fun x y => if x + a = y then 1 else 0

def matrix (w : A → R) : Matrix A A R :=
  Matrix.of fun x y => w (y - x)

omit [CommRing R] in
theorem matrix_apply (w : A → R) (x y : A) : matrix w x y = w (y - x) := rfl

variable [Fintype A] [DecidableEq A]

theorem resolution (w : A → R) :
    matrix w = ∑ a, w a • translate R a := by
  ext x y
  rw [matrix_apply, Matrix.sum_apply, Fintype.sum_eq_single (y - x)]
  · simp [translate]
  intro a ha
  have h : x + a ≠ y := fun he => ha (by rw [← he, add_sub_cancel_left])
  simp [translate, h]

omit [Fintype A] in
theorem translate_zero : translate R (0 : A) = 1 := by
  ext i j
  simp [translate, Matrix.one_apply]

theorem translate_mul (a b : A) :
    translate R a * translate R b = translate R (a + b) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_eq_single (i + a)]
  · simp [translate, add_assoc]
  intro x hx
  simp [translate, Ne.symm hx]

theorem translate_pow (a : A) (n : ℕ) : translate R a ^ n = translate R (n • a) := by
  induction n with
  | zero => rw [zero_smul, pow_zero, translate_zero]
  | succ n ih => rw [pow_succ, ih, translate_mul, succ_nsmul]

theorem weighted_commute (w : A → R) (a b : A) :
    Commute (w a • translate R a) (w b • translate R b) := by
  have h : Commute (translate R a) (translate R b) := by
    change _ * _ = _ * _
    rw [translate_mul, translate_mul, add_comm]
  exact (h.smul_left (w a)).smul_right (w b)

variable {p : ℕ} [Fact p.Prime] [CharP R p]

theorem sum_power (w : A → R) (s : Finset A) :
    (∑ a ∈ s, w a • translate R a) ^ p =
    ∑ a ∈ s, w a ^ p • translate R (p • a) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_pow (Fact.out : p.Prime).ne_zero]
  | @insert a s ha ih =>
    have h := Commute.sum_right s (fun b => w b • translate R b) (w a • translate R a)
      (fun b _ => weighted_commute w a b)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_of_commute p h,
      ih, smul_pow, translate_pow]

theorem power_scalar (w : A → R) (ha : ∀ a : A, p • a = 0) :
    matrix w ^ p = (∑ a, w a) ^ p • (1 : Matrix A A R) := by
  rw [resolution, sum_power, sum_pow_char, Finset.sum_smul]
  exact Finset.sum_congr rfl (fun a _ => by rw [ha, translate_zero])

theorem nilpotent (w : A → R) (ha : ∀ a : A, p • a = 0) (hw : ∑ a, w a = 0) :
    matrix w ^ p = 0 := by
  rw [power_scalar w ha, hw, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul]

end Lec.Convolution
