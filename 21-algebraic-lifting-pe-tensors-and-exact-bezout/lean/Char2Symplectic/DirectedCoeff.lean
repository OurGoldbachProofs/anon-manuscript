import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Network
open Matrix Finset

variable {K : Type} [Field K]

theorem invSum [Fintype K] (hk : 4 < Fintype.card K) : ∑ x : K, x⁻¹ = 0 := by
  have h := Equiv.sum_comp (Equiv.inv K) id
  change ∑ x : K, x⁻¹ = ∑ x : K, x at h
  rw [h]
  simpa using FiniteField.sum_pow_lt_card_sub_one K 1 (by omega)

theorem divSum [CharP K 2] [Fintype K] (hk : 4 < Fintype.card K) : ∑ x : K, x⁻¹ * x = 1 := by
  classical
  have h (x : K) : x⁻¹ * x = 1 - if x = 0 then 1 else 0 := by
    by_cases hx : x = 0 <;> simp [hx]
  have h0 := FiniteField.sum_pow_lt_card_sub_one K 0 (by omega)
  simp only [pow_zero] at h0
  simp only [h, sum_sub_distrib, h0, sum_ite_eq', mem_univ, ↓reduceIte, zero_sub, CharTwo.neg_eq]

theorem coefficient [CharP K 2] [Fintype K] (hk : 4 < Fintype.card K) (a b c d e : K) :
    ∑ x : K, x⁻¹ * (a + x*b + x^2*c + x^3*d + x^4*e) = b := by
  have h (x : K) : x⁻¹ * (a + x*b + x^2*c + x^3*d + x^4*e) =
      x⁻¹*a + (x⁻¹*x)*b + x^1*c + x^2*d + x^3*e := by
    by_cases hx : x = 0
    · simp [hx]
    · field_simp
  simp only [h, sum_add_distrib, ← sum_mul, invSum hk, divSum hk,
    FiniteField.sum_pow_lt_card_sub_one K 1 (by omega),
    FiniteField.sum_pow_lt_card_sub_one K 2 (by omega),
    FiniteField.sum_pow_lt_card_sub_one K 3 (by omega), one_mul, zero_mul, add_zero, zero_add]

variable {α : Type} [DecidableEq α] [Fintype α]

def twoRows (M : Matrix α α K) (i j : α) (u v : α → K) :=
  ((M.updateRow i u).updateRow j v).det

theorem firstAdd (M : Matrix α α K) {i j : α} (h : i ≠ j) (u v w : α → K) :
    twoRows M i j (u+v) w = twoRows M i j u w + twoRows M i j v w := by
  have swap (a : α → K) : (M.updateRow i a).updateRow j w =
      (M.updateRow j w).updateRow i a := by
    ext l k
    simp only [updateRow_apply]
    split_ifs <;> grind
  simp only [twoRows, swap, det_updateRow_add]

theorem firstSmul (M : Matrix α α K) {i j : α} (h : i ≠ j) (a : K) (u w : α → K) :
    twoRows M i j (a • u) w = a * twoRows M i j u w := by
  have swap (b : α → K) : (M.updateRow i b).updateRow j w =
      (M.updateRow j w).updateRow i b := by
    ext l k
    simp only [updateRow_apply]
    split_ifs <;> grind
  simp only [twoRows, swap, det_updateRow_smul]

theorem twoRowsCoeff [CharP K 2] [Fintype K] (hk : 4 < Fintype.card K) (M : Matrix α α K)
    {i j : α} (h : i ≠ j) (u v w y z r : α → K) :
    ∑ x : K, x⁻¹ * twoRows M i j (u + x • v + x^2 • w) (y + x • z + x^2 • r) =
      twoRows M i j v y + twoRows M i j u z := by
  let b := twoRows M i j
  refine Eq.trans ?_ (coefficient hk (b u y) (b v y + b u z)
    (b w y + b v z + b u r) (b w z + b v r) (b w r))
  apply sum_congr rfl
  intro x _
  simp only [firstAdd M h, firstSmul M h]
  simp only [b, twoRows, det_updateRow_add, det_updateRow_smul]
  ring

end Char2Symplectic.Network
