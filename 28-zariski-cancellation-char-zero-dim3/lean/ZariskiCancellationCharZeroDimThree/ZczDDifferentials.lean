import ZariskiCancellationCharZeroDimThree.ZczDInvariant
import ZariskiCancellationCharZeroDimThree.ZczEDifferential
import ZariskiCancellationCharZeroDimThree.ZczDCylinder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k : Type} [CommRing k]

def dX (k : Type) [CommRing k] : Derivation k (A₁ k) (A₁ k) := expTangent (shearX_action k)
def dY (k : Type) [CommRing k] : Derivation k (A₁ k) (A₁ k) := expTangent (shearY_action k)

theorem dX_isLND (k : Type) [CommRing k] : IsLND (dX k) :=
  expTangent_isLND (shearX_action k)

theorem dY_isLND (k : Type) [CommRing k] : IsLND (dY k) :=
  expTangent_isLND (shearY_action k)

theorem dX_on_x (k : Type) [CommRing k] : dX k (x k) = 0 := by
  apply expTangent_kills_fixed (shearX_action k)
  rw [mem_expFixed, shearX, point_x (R := Polynomial (A₁ k))]

theorem dY_on_y (k : Type) [CommRing k] : dY k (y k) = 0 := by
  apply expTangent_kills_fixed (shearY_action k)
  rw [mem_expFixed, shearY, point_y (R := Polynomial (A₁ k))]

theorem dX_on_z (k : Type) [CommRing k] : dX k (z k) = x k := by
  rw [dX, expTangent_apply, shearX, point_z (R := Polynomial (A₁ k))]
  simp

theorem dY_on_z (k : Type) [CommRing k] : dY k (z k) = y k := by
  rw [dY, expTangent_apply, shearY, point_z (R := Polynomial (A₁ k))]
  simp

theorem dX_on_y (k : Type) [CommRing k] : dX k (y k) = 2*z k := by
  rw [dX, expTangent_apply, shearX, point_y (R := Polynomial (A₁ k))]
  simp [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.eval_ofNat]

theorem dY_on_x (k : Type) [CommRing k] : dY k (x k) = 2*z k := by
  rw [dY, expTangent_apply, shearY, point_x (R := Polynomial (A₁ k))]
  simp [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.eval_ofNat]

theorem lnd_intersection [HasUniqueDiv (A₁ k)] {c : k} (hc : 2*c = 1) :
    lndKer (dX k) ⊓ lndKer (dY k) = ⊥ := by
  rw [dX, dY, ← expFixed_tangent_kernel, ← expFixed_tangent_kernel, fixed_inf hc]

theorem ML_A₁ (k : Type) [Field k] [CharZero k] : ML k (A₁ k) = ⊥ := by
  let : HasUniqueDiv (A₁ k) := HasUniqueDiv.of_isTorsionFree k (A₁ k)
  exact bot_unique (ML_le_ML_exp.trans (ML_exp_A₁ (mul_inv_cancel₀ two_ne_zero)).le)

def cylinderField (k : Type) [Field k] [NeZero (2 : k)] :
    Polynomial (A₁ k) ≃ₐ[k] Polynomial (A₂ k) :=
  cylinderEquiv _ (mul_inv_cancel₀ two_ne_zero)

end ZariskiCancellationCharZeroDimThree.Danielewski
