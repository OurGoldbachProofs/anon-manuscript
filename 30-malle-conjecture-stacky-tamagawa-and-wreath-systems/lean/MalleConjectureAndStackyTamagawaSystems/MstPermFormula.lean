import MalleConjectureAndStackyTamagawaSystems.MstPermProjection
import MalleConjectureAndStackyTamagawaSystems.MstPermReturn
import MalleConjectureAndStackyTamagawaSystems.MstPermPowers
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α β : Type*} [Fintype α] [Fintype β]

theorem perm_period_in_block (f : β → Equiv.Perm α) (h : Equiv.Perm β) (y : β) (x : α) :
    Function.minimalPeriod (blockPerm f h) (y, x) =
      Function.minimalPeriod h y * Function.minimalPeriod (blockReturn f h y) x := by
  have hi : Function.Injective (Prod.mk y : α → β × α) :=
    fun _ _ he => congrArg Prod.snd he
  have hd : Function.minimalPeriod h y ∣ Function.minimalPeriod (blockPerm f h) (y, x) :=
    block_period_dvd f h (y, x)
  rw [← perm_period_embedding (blockReturn_intertwines f h y) hi x, perm_period_pow,
    Nat.gcd_eq_right hd, Nat.mul_div_cancel' hd]

theorem permOrbitCount_wreath (f : β → Equiv.Perm α) (h : Equiv.Perm β) :
    (permOrbitCount (blockPerm f h) : ℚ) =
      ∑ y, (permOrbitCount (blockReturn f h y) : ℚ) / Function.minimalPeriod h y := by
  rw [permOrbitCount_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [permOrbitCount_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [perm_period_in_block, Nat.cast_mul, mul_inv_rev]

/-- A complete index formula for imprimitive wreath products. Dividing by
the block period counts one return contribution per cycle of blocks. -/
theorem permIndex_wreath (f : β → Equiv.Perm α) (h : Equiv.Perm β) :
    (permIndex (blockPerm f h) : ℚ) =
      (Fintype.card α : ℚ) * permIndex h +
      ∑ y, (permIndex (blockReturn f h y) : ℚ) / Function.minimalPeriod h y := by
  rw [permIndex, Nat.cast_sub (permOrbitCount_le _), permOrbitCount_wreath,
    Fintype.card_prod, Nat.cast_mul, permIndex, Nat.cast_sub (permOrbitCount_le h),
    permOrbitCount_sum, mul_sub, Finset.mul_sum, sub_add, mul_comm (Fintype.card α : ℚ),
    ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun y _ => by
    rw [permIndex, Nat.cast_sub (permOrbitCount_le _), sub_div, div_eq_mul_inv, div_eq_mul_inv, sub_sub_cancel]

end MalleConjectureAndStackyTamagawaSystems
