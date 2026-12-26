import OddPrimeSelmerLifting.Curves
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting.GenusZero

namespace Lifting
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- First-order trace and determinant constraints in a cyclic basis:
the matrix [[0,-d],[1,t]] multiplies the error on the right. -/
theorem tangent {a b c e t d : K}
    (det : a+e = 0) (tr : b-d*c+t*e = 0) :
    -d*c+b = t*a ∧ -d*e-a*d+t*b = t*b ∧ a+t*c+e = t*c ∧
    b+2*t*e-d*c = t*e := by
  exact ⟨by linear_combination tr - t*det, by linear_combination -d*det,
    by linear_combination det, by linear_combination tr⟩

/-- Solve the conjugation equation inside the actual stable subspace.
The first case is the binary layer, where conjugation has order three. -/
theorem order_three (T : V →ₗ[K] V) (W : V → Prop)
    (stable : ∀ z, W z → W (T z)) (linear : ∀ a b : K, ∀ x y, W x → W y → W (a • x + b • y))
    {x : V} (hx : W x) (trace : T (T x) + T x + x = 0) (three : (3 : K) ≠ 0) :
    ∃ y, W y ∧ T y - y = x := by
  let u : K := 3⁻¹
  have hu : (3:K)*u = 1 := mul_inv_cancel₀ three
  refine ⟨(-u) • T x + (-2*u) • x, linear _ _ _ _ (stable _ hx) hx, ?_⟩
  have e : T (T x) = -(T x) - x := by
    rw [sub_eq_add_neg, ← neg_add_rev, add_comm x]
    exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact trace)
  rw [map_add, map_smul, map_smul, e]
  rw [show (-2:K)*u = -u + -u by ring]
  have ee : u • x + u • x + u • x = x := by
    rw [← add_smul, ← add_smul, show u+u+u = (3:K)*u by ring, hu, one_smul]
  simp only [neg_smul, add_smul, smul_sub, smul_neg]
  conv => rhs; rw [← ee]
  abel

theorem order_two (T : V →ₗ[K] V) (W : V → Prop)
    (sm : ∀ a : K, ∀ z, W z → W (a • z))
    {x : V} (hx : W x) (trace : T x = -x) (two : (2 : K) ≠ 0) :
    ∃ y, W y ∧ T y - y = x := by
  refine ⟨(-(2:K)⁻¹) • x, sm _ _ hx, ?_⟩
  rw [map_smul, trace, smul_neg, neg_smul, neg_neg, sub_neg_eq_add,
    ← add_smul, ← two_mul, mul_inv_cancel₀ two, one_smul]

/-- Numeric trace and determinant tests. The traces themselves come
from separate finite-field point counts. -/
theorem levels :
    3 % 9 ≠ 15 % 9 ∧ 3 % 6 = 15 % 6 ∧ 29 % 72 = 101 % 72 ∧
    5184 = 2^6 * 3^4 ∧ 6653%5184 = 17021%5184 ∧
    6653%72 = 29 ∧ 17021%72 = 29 ∧ 63%2 = 1 ∧ 63%3 = 0 := by decide

end Lifting

end OddPrimeSelmerLifting.GenusZero
