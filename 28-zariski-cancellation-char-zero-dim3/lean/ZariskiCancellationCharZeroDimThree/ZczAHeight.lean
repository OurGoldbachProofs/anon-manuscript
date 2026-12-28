import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Ideal.Height

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {A : Type*} [CommRing A] [IsDomain A]

/-- In a one-dimensional domain all maximal ideals are nonzero. -/
theorem aeh_nonzero_maximal (hd : ringKrullDim A = 1) (I : Ideal A) [hI : I.IsMaximal] :
    I ≠ ⊥ := by
  apply Ring.ne_bot_of_isMaximal_of_not_isField hI
  intro h
  exact zero_ne_one ((ringKrullDim_eq_zero_of_isField h).symm.trans hd)

/-- Maximal ideals have height exactly one, without assuming local regularity. -/
theorem aeh_height_one (hd : ringKrullDim A = 1) (I : Ideal A) [I.IsMaximal] :
    I.height = 1 := by
  apply le_antisymm
  · apply WithBot.coe_le_coe.mp
    rw [WithBot.coe_one, ← hd]
    exact I.height_le_ringKrullDim_of_isPrime
  · rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    exact aeh_nonzero_maximal hd I

end ZariskiCancellationCharZeroDimThree
