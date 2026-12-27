import SerreUniformitySiegelAndNonSplitCartan.SusCBorel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Cartan

open Matrix
variable {k : Type*} [Field k]

def borelDet (k : Type*) [Field k] : borel k →* kˣ :=
  GeneralLinearGroup.det.comp (borel k).subtype

theorem borelDet_onto (k : Type*) [Field k] : Function.Surjective (borelDet k) := by
  intro a
  refine ⟨⟨_,triangle_mem a 1 0⟩, Units.ext ?_⟩
  change (!![a.val, (0:k); 0,1]).det = a.val
  simp

theorem special_borel_order [Finite k] :
    Nat.card (borelDet k).ker = Nat.card k * (Nat.card k - 1) := by
  have h := (borelDet k).ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (borelDet_onto k),
    Subgroup.card_top, Nat.card_units, borel_order, sq, ← mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt Finite.one_lt_card) h

theorem special_borel_index [Finite k] :
    Nat.card (borelDet k).ker * (Nat.card k + 1) =
      Nat.card (SpecialLinearGroup (Fin 2) k) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := kˣ))
  rw [Matrix.card_SL_mul_card_units, ← (borel k).card_mul_index, borel_index,
    special_borel_order, Nat.card_units, borel_order]
  ring

end SerreUniformitySiegelAndNonSplitCartan.Cartan
