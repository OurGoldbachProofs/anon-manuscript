import ZariskiCancellationCharZeroDimThree.ZczWDivides
import ZariskiCancellationCharZeroDimThree.ZczVJoint

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Rees

noncomputable section

variable {k : Type} [Field k]
variable {D : Derivation k (Cubic.Three k) (Cubic.Three k)}
variable {E : Derivation k (R k) (R k)} {e : ℕ}

def Rescale (e : ℕ) (D : Derivation k (Cubic.Three k) (Cubic.Three k))
    (E : Derivation k (R k) (R k)) : Prop :=
  ∀ (u : kˣ) (a : R k), atUnit k u (E a) =
    algebraMap k (Cubic.Three k) (u:k)^e * D (atUnit k u a)

theorem dil_fiber (u r : kˣ) :
    (atUnit k u).comp (dil r) = atUnit k (r*u) := by
  apply extR k <;> simp [mul_pow, mul_assoc, mul_comm, mul_left_comm]

variable [CharZero k]

theorem rescale_P (he : Rescale e D E) : E (P k) = 0 := by
  apply atUnit_joint_zero
  intro u
  rw [he, atUnit_P, D.map_algebraMap, mul_zero]

theorem rescale_shift (he : Rescale e D E) (u : kˣ) (b : R k) :
    dil u (E b) = algebraMap k (R k) (u:k)^e * E (dil u b) := by
  apply atUnit_joint
  intro r
  rw [← AlgHom.comp_apply, dil_fiber, he, map_mul, map_pow, AlgHom.commutes,
    he, ← AlgHom.comp_apply (atUnit k r) (dil u), dil_fiber,
    Units.val_mul, map_mul, mul_pow, mul_assoc]

theorem rescale_top (he : Rescale e D E) :
    z k ∣ spec k (E (Z k)) := by
  apply above_zero (e+1)
  intro u
  have hv : E ((algebraMap k (R k) (u:k))^2) = 0 := by rw [← map_pow, E.map_algebraMap]
  rw [rescale_shift he, dil_Z, E.leibniz, hv, smul_zero, add_zero, smul_eq_mul]
  ring

theorem rescale_bottom (he : Rescale 0 D E) : X k ∣ E (X k) := by
  apply below_zero
  intro u
  rw [rescale_shift he, pow_zero, one_mul, dil_X, E.leibniz, E.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

end

end ZariskiCancellationCharZeroDimThree.Rees
