import MalleConjectureAndStackyTamagawaSystems.MstPermWeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α : Type*}

theorem perm_period_translation [AddGroup α] (a x : α) :
    Function.minimalPeriod (Equiv.addLeft a) x = addOrderOf a := by
  have he (n : ℕ) : (⇑(Equiv.addLeft a))^[n] x = n • a + x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, succ_nsmul', add_assoc]
      rfl
  apply Nat.dvd_antisymm
  · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
    change (⇑(Equiv.addLeft a))^[addOrderOf a] x = x
    rw [he, addOrderOf_nsmul_eq_zero, zero_add]
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    have h := Function.iterate_minimalPeriod (f := Equiv.addLeft a) (x := x)
    rw [he] at h
    exact add_right_cancel (h.trans (zero_add x).symm)

theorem permIndex_translation [AddGroup α] [Fintype α] (a : α) :
    (permIndex (Equiv.addLeft a) : ℚ) = (Fintype.card α : ℚ) * cycleShare (addOrderOf a) := by
  rw [permIndex_sum]
  simp only [perm_period_translation, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem permOrbitCount_translation [AddGroup α] [Fintype α] (a : α) :
    permOrbitCount (Equiv.addLeft a) = Fintype.card α / addOrderOf a := by
  have hq := permOrbitCount_sum (Equiv.addLeft a)
  simp only [perm_period_translation, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← div_eq_mul_inv] at hq
  have hd : addOrderOf a ∣ Fintype.card α := by
    simpa only [Nat.card_eq_fintype_card] using addOrderOf_dvd_natCard a
  apply Nat.cast_injective (R := ℚ)
  rw [hq, div_eq_iff (Nat.cast_ne_zero.mpr (addOrderOf_pos a).ne'), ← Nat.cast_mul,
    Nat.div_mul_cancel hd]

theorem permIndex_translation_nat [AddGroup α] [Fintype α] (a : α) :
    permIndex (Equiv.addLeft a) = Fintype.card α - Fintype.card α / addOrderOf a := by
  rw [permIndex, permOrbitCount_translation]

end MalleConjectureAndStackyTamagawaSystems
