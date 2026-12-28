import ZariskiCancellationCharZeroDimThree.ZczJWeights
import Mathlib.Algebra.Polynomial.Expand

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Asanuma

variable {k : Type} [Field k]

theorem scale_scalar_pow (u : kˣ) (n : ℕ) :
    Danielewski.scalar (A k) (u ^ n) = Danielewski.scalar (A k) u ^ n := by
  rw [Danielewski.scalar, Danielewski.scalar, Units.val_pow_eq_pow_val, map_pow]

variable [CharP k 2] [Infinite k]

/-- Compare the numerator of a reparametrized orbit with the original
cleared polynomial. The reparametrization u ↦ u^N need not be surjective. -/
theorem orbit_expand_identity {a : A k} {p q : Polynomial (A k)} {m N r s : ℕ}
    (hq : ∀ u : kˣ, q.eval (Danielewski.scalar (A k) u) =
      Danielewski.scalar (A k) u ^ m * scale u a)
    (hp : ∀ u : kˣ, Danielewski.scalar (A k) u ^ r * p.eval (Danielewski.scalar (A k) u) =
      Danielewski.scalar (A k) u ^ s * scale (u ^ N) a) :
    Polynomial.X ^ (N * m + r) * p = Polynomial.X ^ s * Polynomial.expand (A k) N q := by
  apply scalar_ext
  intro u
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, pow_add, mul_assoc, hp,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.expand_eq_comp_X_pow, Polynomial.eval_comp, Polynomial.eval_pow,
    Polynomial.eval_X, ← scale_scalar_pow u N, hq, scale_scalar_pow, pow_mul]
  ring

/-- Every nonzero coefficient of p is a coefficient of the cleared
polynomial, with the stated affine relation between the indices. -/
theorem orbit_expand_index {C : Type} [CommRing C] {N r s i : ℕ} {p q : Polynomial C}
    (hN : 0 < N)
    (h : Polynomial.X ^ r * p = Polynomial.X ^ s * Polynomial.expand C N q)
    (hi : p.coeff i ≠ 0) : ∃ j, i + r = N * j + s ∧ p.coeff i = q.coeff j := by
  have he := (Polynomial.coeff_X_pow_mul p r i).symm
  rw [h, Polynomial.coeff_X_pow_mul'] at he
  split at he
  next hs =>
    rw [Polynomial.coeff_expand hN] at he
    split at he
    next hd =>
      refine ⟨_, ?_, he⟩
      rw [Nat.mul_div_cancel' hd, Nat.sub_add_cancel hs]
    next => exact False.elim (hi he)
  next => exact False.elim (hi he)

end ZariskiCancellationCharZeroDimThree.Asanuma
