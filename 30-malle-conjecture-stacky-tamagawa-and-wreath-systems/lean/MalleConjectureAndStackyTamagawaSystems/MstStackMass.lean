import MalleConjectureAndStackyTamagawaSystems.MstTameVolume
import Mathlib.Algebra.Group.ConjFinite
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {G : Type*} [Group G]

noncomputable def classMass (q : ℕ) (c : ConjClasses G) : ℚ :=
  (Nat.card (tamePairs q c) : ℚ) / Nat.card G

theorem massAtFixed [Fintype G] (q : ℕ) (c : ConjClasses G) (h : fixedClass q c) :
    classMass q c = 1 := by
  have hn : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
  rw [classMass, stableVolume q c h, div_self hn]

theorem massAtMoving [Fintype G] (q : ℕ) (c : ConjClasses G) (h : ¬fixedClass q c) :
    classMass q c = 0 := by
  classical
  rw [classMass, tameVolume, ite_eq_right h, Nat.cast_zero, zero_div]

theorem classMassIndicator [Fintype G] (q : ℕ) (c : ConjClasses G) [Decidable (fixedClass q c)] :
    classMass q c = if fixedClass q c then 1 else 0 := by
  split
  · exact massAtFixed _ _ ‹_›
  · exact massAtMoving _ _ ‹_›

end MalleConjectureAndStackyTamagawaSystems
