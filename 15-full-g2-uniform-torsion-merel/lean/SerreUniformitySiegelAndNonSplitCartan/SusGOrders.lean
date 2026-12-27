import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Adelic

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

variable (p : ℕ) [Fact p.Prime]

theorem slCard : Nat.card SL(2, ZMod p) = p * (p ^ 2 - 1) := by
  have hp : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  rw [Matrix.card_SL_field, ZMod.card, Fin.prod_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  rw [show p ^ 2 - p = p * (p - 1) by rw [Nat.mul_sub, mul_one, sq],
    ← mul_assoc, Nat.mul_div_cancel _ hp, mul_comm]

theorem slCenterCard (hp : p ≠ 2) : Nat.card (Subgroup.center SL(2, ZMod p)) = 2 := by
  rw [Nat.card_congr (center_equiv_rootsOfUnity' (R := ZMod p) (0 : Fin 2)).toEquiv,
    Fintype.card_fin]
  exact (IsPrimitiveRoot.neg_one (R := ZMod p) p hp).card_rootsOfUnity

theorem pslCardTwice (hp : p ≠ 2) : Nat.card PSL(2, ZMod p) * 2 = p * (p ^ 2 - 1) := by
  rw [← slCard p]
  conv => lhs; rhs; rw [← slCenterCard p hp]
  exact Subgroup.index_mul_card (Subgroup.center SL(2, ZMod p))

theorem pslCard (hp : p ≠ 2) : Nat.card PSL(2, ZMod p) = p * (p ^ 2 - 1) / 2 := by
  rw [← pslCardTwice p hp, Nat.mul_div_cancel _ (by decide : 0 < 2)]

end SerreUniformitySiegelAndNonSplitCartan.Adelic
