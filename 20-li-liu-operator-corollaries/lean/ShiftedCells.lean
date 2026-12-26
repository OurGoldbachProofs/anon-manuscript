import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ShiftedCells

theorem movingAverage {α : Type*} [Fintype α] (w d : α → ℝ)
    (mu : ℝ) (ht : ∑ i, w i = 1) (h : ∑ i, w i*d i = mu) :
    ∑ i, w i * (d i - mu)^2 = ∑ i, w i * (d i)^2 - mu^2 := by
  simp_rw [show ∀ i, w i*(d i-mu)^2 =
    w i*d i^2 - w i*d i*(2*mu)+w i*mu^2 by intro i; ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, h, ht]
  ring

theorem binaryVariance (p : ℝ) :
    p*(1-p)^2 + (1-p)*p^2 ≤ 1/4 := by nlinarith [sq_nonneg (p-1/2)]

theorem secondOrder (x y : ℝ) :
    (|x|+|y|)^2 ≤ 2*(x^2+y^2) := by
  nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]

theorem margin :
    (99997:ℚ)/100000 * (1+2*380*(1/4+(17/40)^2)*4/6711^2) < 1 ∧
    (42:ℚ)/100 + 4180/1600^2 < 17/40 := by norm_num

theorem shifts (x y z a b : ℝ) (h : x+y+z+a+b=6708) :
    (x+3/5)+(y+3/5)+(z+3/5)+(a+3/5)+(b+3/5)=2*(6711/2) := by linarith

theorem trim (p q x y : ℝ) (hx : x ≤ 6*p) (hy : y ≤ 4*q) :
    x+y ≤ 6*p+4*q := by linarith

end ShiftedCells

#print axioms ShiftedCells.movingAverage
#print axioms ShiftedCells.binaryVariance
#print axioms ShiftedCells.secondOrder
#print axioms ShiftedCells.margin
#print axioms ShiftedCells.shifts
#print axioms ShiftedCells.trim
