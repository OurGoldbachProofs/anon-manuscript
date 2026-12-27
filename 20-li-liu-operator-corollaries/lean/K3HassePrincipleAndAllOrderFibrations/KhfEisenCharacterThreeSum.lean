import K3HassePrincipleAndAllOrderFibrations.KhfEisenCharacterThreeOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Eisen

/-! Three-variable convolution and its coordinate sums. -/

open Finset

variable {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) E}

lemma convolutionPair (h : χ ≠ 1) (h3 : χ ^ 3 = 1) (t : ZMod p) :
    ∑ y, χ y * χ (t - y) = χ t ^ 2 * jacobiSum χ χ := by
  by_cases ht : t = 0
  · subst t
    have h' : χ * χ ≠ 1 := by rw [← pow_two, ← cubicInv h3]; exact inv_ne_one.mpr h
    have hm (y : ZMod p) : χ (-y) = χ y := by
      rw [neg_eq_neg_one_mul y, map_mul, MulChar.val_neg_one_eq_one_of_odd_order (by decide) h3,
        one_mul]
    simp_rw [zero_sub, hm,
      ← MulChar.mul_apply, MulChar.sum_eq_zero_of_ne_one h', χ.map_zero, zero_pow two_ne_zero,
      zero_mul]
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ t ht), jacobiSum, mul_sum]
  apply sum_congr rfl
  intro y _
  change χ (t * y) * χ (t - t * y) = _
  rw [← mul_one_sub, map_mul, map_mul, sq, mul_mul_mul_comm]

lemma convolutionTriple (h : χ ≠ 1) (h3 : χ ^ 3 = 1) :
    (∑ a : ZMod p × ZMod p, χ (a.1 * a.2 * (1 - a.1 - a.2))) = -jacobiSum χ χ := by
  have hj : ∑ x, χ x * χ (1 - x) ^ 2 = -1 := by
    have hji := jacobiSum_nontrivial_inv h
    rw [jacobiSum, cubicInv h3, MulChar.val_neg_one_eq_one_of_odd_order (by decide) h3] at hji
    simpa only [MulChar.pow_apply' χ two_ne_zero] using hji
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ x, (χ x * χ (1 - x) ^ 2) * jacobiSum χ χ := by
      apply sum_congr rfl
      intro x _
      rw [mul_assoc, ← convolutionPair h h3, mul_sum]
      apply sum_congr rfl
      intro y _
      simp only [map_mul, mul_assoc]
    _ = _ := by rw [← sum_mul, hj, neg_one_mul]

def coordinate (χ : MulChar (ZMod p) E) (x y z : ZMod p) : ℤ :=
  if y = 0 ∨ z = 0 then 0 else (χ x).im

lemma coordinate_split (χ : MulChar (ZMod p) E) (x y : ZMod p) :
    coordinate χ x y (1 - x - y) =
      (χ x).im - (if y = 0 then (χ x).im else 0) -
      (if y = 1 - x then (χ x).im else 0) := by
  simp only [coordinate, sub_eq_zero]
  by_cases hy : y = 0
  · subst y
    by_cases hx : x = 1
    · simp [hx]; rfl
    · simp [Ne.symm (sub_ne_zero.mpr (Ne.symm hx))]
  · by_cases hx : y = 1 - x
    · simp only [hy, hx.symm, or_true, ↓reduceIte, sub_zero, sub_self]
    · simp [hy, hx, Ne.symm hx]

lemma sumIm (h : χ ≠ 1) : ∑ x, (χ x).im = 0 := by
  simpa only [map_sum, QuadraticAlgebra.imₗ_apply, map_zero]
    using congrArg (QuadraticAlgebra.imₗ (-1 : ℤ) (-1)) (MulChar.sum_eq_zero_of_ne_one h)

lemma sumCoordinate (h : χ ≠ 1) :
    (∑ a : ZMod p × ZMod p, coordinate χ a.1 a.2 (1 - a.1 - a.2)) = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [coordinate_split, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq',
    mem_univ, ↓reduceIte, ← mul_sum, sumIm h, mul_zero, sub_zero]

def correction (χ : MulChar (ZMod p) E) (x y z : ZMod p) : ℤ :=
  (χ (x * y * z)).im - coordinate χ x y z - coordinate χ y z x - coordinate χ z x y

lemma sumCorrection (h : χ ≠ 1) (h3 : χ ^ 3 = 1) :
    (∑ a : ZMod p × ZMod p, correction χ a.1 a.2 (1 - a.1 - a.2)) =
    -(jacobiSum χ χ).im := by
  have h₁ := sumRotation (coordinate χ)
  have h₂ := sumRotation (fun x y z => coordinate χ y z x)
  have ht := congrArg (QuadraticAlgebra.imₗ (-1 : ℤ) (-1)) (convolutionTriple h h3)
  simp only [map_sum, map_neg, QuadraticAlgebra.imₗ_apply] at ht
  simp only [correction, sum_sub_distrib, h₂, h₁, sumCoordinate h, sub_zero, ht]

end Eisen
end K3HassePrincipleAndAllOrderFibrations
