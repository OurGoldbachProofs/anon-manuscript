import ZariskiCancellationCharZeroDimThree.ZczDOrbit
import ZariskiCancellationCharZeroDimThree.ZczLTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k : Type} [Field k]

/-- Reweight the conjugate derivation by an integral power of the parameter. -/
def deform (D : Derivation k (A₂ k) (A₂ k)) (e : ℕ) (t : kˣ) :
    Derivation k (A₂ k) (A₂ k) :=
  (t : k) ^ e • pushLnd (dilation t) D

theorem deform_apply (D : Derivation k (A₂ k) (A₂ k)) (e : ℕ) (t : kˣ) (a : A₂ k) :
    deform D e t a = scalar (A₂ k) t ^ e * dilate t (D (dilate t⁻¹ a)) := by
  rw [deform, smul_apply, Algebra.smul_def (R := k) (A := A₂ k), map_pow, pushLnd_apply,
    dilation_symm, dilation_apply, scalar]

theorem deform_succ (D : Derivation k (A₂ k) (A₂ k)) (e : ℕ) (t : kˣ) (a : A₂ k) :
    deform D (e+1) t a = scalar (A₂ k) t * deform D e t a := by
  rw [deform_apply, deform_apply, pow_succ', mul_assoc]

theorem deform_x (D : Derivation k (A₂ k) (A₂ k)) (t : kˣ) :
    scalar (A₂ k) t * deform D 0 t (x₂ k) = dilate t (D (x₂ k)) := by
  rw [deform_apply, pow_zero, one_mul, dilate_x, Derivation.leibniz,
    show D (scalar (A₂ k) t⁻¹) = 0 from D.map_algebraMap _, smul_zero, add_zero,
    smul_eq_mul, map_mul, scalar_fixed, ← mul_assoc, scalar_inverse, one_mul]

theorem deform_x_succ (D : Derivation k (A₂ k) (A₂ k)) (e : ℕ) (t : kˣ) :
    deform D (e+1) t (x₂ k) = scalar (A₂ k) t ^ e * dilate t (D (x₂ k)) := by
  rw [deform_apply, pow_succ, mul_assoc]
  have he := deform_x D t
  rw [deform_apply, pow_zero, one_mul] at he
  rw [he]

theorem deform_y (D : Derivation k (A₂ k) (A₂ k)) (e : ℕ) (t : kˣ) :
    deform D e t (y₂ k) = scalar (A₂ k) t ^ (e+2) * dilate t (D (y₂ k)) := by
  rw [deform_apply, dilate_y, inv_inv, Derivation.leibniz]
  have hc : D (scalar (A₂ k) t ^ 2) = 0 := by
    rw [scalar, ← map_pow, Derivation.map_algebraMap]
  rw [hc, smul_zero, add_zero, smul_eq_mul, map_mul, map_pow, scalar_fixed, pow_add, mul_assoc]

theorem deform_z (D : Derivation k (A₂ k) (A₂ k)) (e : ℕ) (t : kˣ) :
    deform D e t (z₂ k) = scalar (A₂ k) t ^ e * dilate t (D (z₂ k)) := by
  rw [deform_apply, dilate_z]

end ZariskiCancellationCharZeroDimThree.Danielewski
