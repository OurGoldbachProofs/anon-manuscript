import ZariskiCancellationCharZeroDimThree.ZczHBase
import ZariskiCancellationCharZeroDimThree.ZczDRegular
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Asanuma

variable {k : Type} [Field k]

theorem scale_relation (u : kˣ) :
    (Danielewski.scalar (A k) u * x k) ^ 2 *
      (Danielewski.scalar (A k) u⁻¹ ^ 2 * y k) = z k ^ 4 + t k + t k ^ 6 := by
  calc
    _ = (Danielewski.scalar (A k) u * Danielewski.scalar (A k) u⁻¹) ^ 2 *
        (x k ^ 2 * y k) := by ring
    _ = _ := by rw [Danielewski.scalar_inverse, one_pow, one_mul, rel]

/-- Dilation with weights 1, -2, 0, 0. -/
noncomputable def scale (u : kˣ) : A k →ₐ[k] A k :=
  mkA k _ _ _ _ (scale_relation u)

@[simp] theorem scale_x (u : kˣ) :
    scale u (x k) = Danielewski.scalar (A k) u * x k := mkA_x k _ _ _ _ _

@[simp] theorem scale_y (u : kˣ) :
    scale u (y k) = Danielewski.scalar (A k) u⁻¹ ^ 2 * y k := mkA_y k _ _ _ _ _

@[simp] theorem scale_z (u : kˣ) : scale u (z k) = z k := mkA_z k _ _ _ _ _

@[simp] theorem scale_t (u : kˣ) : scale u (t k) = t k := mkA_t k _ _ _ _ _

@[simp] theorem scale_scalar (u v : kˣ) :
    scale u (Danielewski.scalar (A k) v) = Danielewski.scalar (A k) v :=
  (scale u).commutes _

theorem scale_scalar_mul (u v : kˣ) :
    Danielewski.scalar (A k) (u * v) = Danielewski.scalar (A k) u * Danielewski.scalar (A k) v :=
  map_mul (algebraMap k (A k)) _ _

theorem scale_one : scale (1 : kˣ) = AlgHom.id k (A k) := by
  apply extA k
  · rw [scale_x, Danielewski.scalar_one, one_mul, AlgHom.id_apply]
  · rw [scale_y, inv_one, Danielewski.scalar_one, one_pow, one_mul, AlgHom.id_apply]
  · rw [scale_z, AlgHom.id_apply]
  · rw [scale_t, AlgHom.id_apply]

theorem scale_comp (u v : kˣ) : (scale u).comp (scale v) = scale (u * v) := by
  apply extA k
  · rw [AlgHom.comp_apply, scale_x, map_mul, scale_scalar, scale_x, scale_x, scale_scalar_mul]
    ring
  · rw [AlgHom.comp_apply, scale_y, map_mul, map_pow, scale_scalar, scale_y, scale_y,
      mul_inv_rev, scale_scalar_mul]
    ring
  · rw [AlgHom.comp_apply, scale_z, scale_z, scale_z]
  · rw [AlgHom.comp_apply, scale_t, scale_t, scale_t]

theorem scale_inverse (u : kˣ) : (scale u).comp (scale u⁻¹) = AlgHom.id k (A k) := by
  rw [scale_comp, mul_inv_cancel, scale_one]

theorem scale_mul_apply (u v : kˣ) (a : A k) : scale u (scale v a) = scale (u * v) a :=
  AlgHom.congr_fun (scale_comp u v) a

end ZariskiCancellationCharZeroDimThree.Asanuma
