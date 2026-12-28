import ZariskiCancellationCharZeroDimThree.ZczJWeights
import ZariskiCancellationCharZeroDimThree.ZczIScale
import ZariskiCancellationCharZeroDimThree.ZczECoaction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Asanuma

noncomputable section

variable {k : Type} [Field k]
variable {φ : A k →ₐ[k] Polynomial (A k)} {N e r s : ℕ} {a : A k}

def dilation (u : kˣ) : A k ≃ₐ[k] A k :=
  AlgEquiv.ofAlgHom (scale u) (scale u⁻¹) (scale_inverse u) (by simpa using scale_inverse u⁻¹)

abbrev sc (u : kˣ) := Danielewski.scalar (A k) u

def curve (φ : A k →ₐ[k] Polynomial (A k)) (N e : ℕ) (u : kˣ) :=
  scaled φ (dilation (u^N)) (algebraMap k (A k) ((u:k)^e))

def Track (N r s : ℕ) (a : A k) : Prop :=
  ∀ u : kˣ, sc u ^ r * scale (u^N)⁻¹ a = sc u ^ s * a

theorem sc_pow (u : kˣ) (n : ℕ) : sc (u^n) = sc u ^ n := by
  rw [sc, Danielewski.scalar, Units.val_pow_eq_pow_val, map_pow]
  rfl

theorem track_x (k : Type) [Field k] (N : ℕ) : Track N N 0 (x k) := by
  intro u
  rw [scale_x, pow_zero, ← sc_pow, ← mul_assoc, Danielewski.scalar_inverse]

theorem track_y (k : Type) [Field k] (N : ℕ) : Track N 0 (2*N) (y k) := by
  intro u
  rw [scale_y, inv_inv, pow_zero, one_mul, mul_comm 2 N, pow_mul, ← sc_pow u N]

theorem track_z (k : Type) [Field k] (N : ℕ) : Track N 0 0 (z k) :=
  fun u => by rw [scale_z]

theorem track_t (k : Type) [Field k] (N : ℕ) : Track N 0 0 (t k) :=
  fun u => by rw [scale_t]

theorem coeff_scaled {B : Type} [CommRing B] (q : Polynomial B) (b : B) (i : ℕ) :
    (q.comp (Polynomial.C b * Polynomial.X)).coeff i = b^i * q.coeff i := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, Polynomial.coeff_add, mul_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h
    · subst i
      ring
    · ring

end

end ZariskiCancellationCharZeroDimThree.Asanuma
