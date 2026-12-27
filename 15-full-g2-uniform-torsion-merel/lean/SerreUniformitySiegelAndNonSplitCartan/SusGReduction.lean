import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Adelic

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

local notation "Mat" => Matrix (Fin 2) (Fin 2)
variable {p r : ℕ} [NeZero r]

theorem castMulEntry {R : Type*} [CommRing R] (p n : ℕ) (A : Mat R) (i j : Fin 2) :
    ((p : Mat R)^n * A) i j = (p : R)^n * A i j := by
  rw [← Nat.cast_pow, ← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_pow]

theorem castKernel (hr : p ∣ r) (A : Mat (ZMod r))
    (h : (ZMod.castHom hr (ZMod p)).mapMatrix A = 0) : (p : Mat (ZMod r)) ∣ A := by
  have aux (i j : Fin 2) : (p : ZMod r) ∣ A i j := by
    have hi : (ZMod.castHom hr (ZMod p)) (A i j) = 0 := congr($h i j)
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hi
    simpa only [ZMod.natCast_zmod_val] using Nat.cast_dvd_cast (α := ZMod r) hi
  choose B hb using aux
  refine ⟨Matrix.of B, ?_⟩
  ext i j
  rw [hb i j]
  simpa only [pow_one, Matrix.of_apply] using (castMulEntry p 1 (Matrix.of B) i j).symm

theorem liftedDifference (hr : p ∣ r) {x y : SL(2, ZMod r)}
    (h : SpecialLinearGroup.map (ZMod.castHom hr (ZMod p)) x =
         SpecialLinearGroup.map (ZMod.castHom hr (ZMod p)) y) :
    (p : Mat (ZMod r)) ∣ x.val - y.val := by
  apply castKernel hr
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val h

end SerreUniformitySiegelAndNonSplitCartan.Adelic
