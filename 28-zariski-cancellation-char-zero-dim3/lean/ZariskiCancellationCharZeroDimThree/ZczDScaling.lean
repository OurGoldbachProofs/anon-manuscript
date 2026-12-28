import ZariskiCancellationCharZeroDimThree.ZczDSecond
import ZariskiCancellationCharZeroDimThree.ZczDRegular
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k : Type} [Field k]

theorem scalar_fixed (f : A₂ k →ₐ[k] A₂ k) (t : kˣ) :
    f (scalar (A₂ k) t) = scalar (A₂ k) t := f.commutes t

def dilate (t : kˣ) : A₂ k →ₐ[k] A₂ k :=
  Charts.atPoint (h := relation k 2)
    (xyz (scalar (A₂ k) t * x₂ k) (scalar (A₂ k) t⁻¹ ^ 2 * y₂ k) (z₂ k))
    ((relation_iff _ 2).mpr (by
      rw [xyz_zero, xyz_one, xyz_two, ← second_eq k]
      calc
        _ = (scalar (A₂ k) t * scalar (A₂ k) t⁻¹)^2 * (x₂ k ^ 2 * y₂ k) := by ring
        _ = _ := by rw [scalar_inverse, one_pow, one_mul]))

theorem dilate_x (t : kˣ) : dilate t (x₂ k) = scalar (A₂ k) t * x₂ k := by
  unfold dilate x₂
  erw [Charts.atPoint_coord (k := k) (R := A₂ k) (h := relation k 2), xyz_zero]

theorem dilate_y (t : kˣ) : dilate t (y₂ k) = scalar (A₂ k) t⁻¹ ^ 2 * y₂ k := by
  unfold dilate y₂
  erw [Charts.atPoint_coord (k := k) (R := A₂ k) (h := relation k 2), xyz_one]

theorem dilate_z (t : kˣ) : dilate t (z₂ k) = z₂ k := by
  unfold dilate z₂
  erw [Charts.atPoint_coord (k := k) (R := A₂ k) (h := relation k 2), xyz_two]

theorem dilate_one : dilate (1 : kˣ) = AlgHom.id k (A₂ k) := by
  apply second_ext
  · rw [dilate_x, scalar_one, one_mul, AlgHom.id_apply]
  · rw [dilate_y, inv_one, scalar_one, one_pow, one_mul, AlgHom.id_apply]
  · rw [dilate_z, AlgHom.id_apply]

theorem dilate_inv (t : kˣ) : (dilate t).comp (dilate t⁻¹) = AlgHom.id k (A₂ k) := by
  apply second_ext
  · rw [AlgHom.comp_apply, dilate_x, map_mul, scalar_fixed, dilate_x, ← mul_assoc,
      mul_comm (scalar (A₂ k) t⁻¹), scalar_inverse, one_mul, AlgHom.id_apply]
  · rw [AlgHom.comp_apply, dilate_y, inv_inv, map_mul, map_pow, scalar_fixed, dilate_y,
      ← mul_assoc, ← mul_pow, scalar_inverse, one_pow, one_mul, AlgHom.id_apply]
  · rw [AlgHom.comp_apply, dilate_z, dilate_z, AlgHom.id_apply]

def dilation (t : kˣ) : A₂ k ≃ₐ[k] A₂ k :=
  AlgEquiv.ofAlgHom (dilate t) (dilate t⁻¹) (dilate_inv t) (by simpa using dilate_inv t⁻¹)

theorem dilation_apply (t : kˣ) (a : A₂ k) : dilation t a = dilate t a := rfl

theorem dilation_symm (t : kˣ) (a : A₂ k) : (dilation t).symm a = dilate t⁻¹ a := rfl

end ZariskiCancellationCharZeroDimThree.Danielewski
