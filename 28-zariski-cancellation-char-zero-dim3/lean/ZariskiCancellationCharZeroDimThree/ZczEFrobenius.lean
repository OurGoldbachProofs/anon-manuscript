import ZariskiCancellationCharZeroDimThree.ZczEPolynomial
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.CharP.Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree

universe u v
variable {k : Type u} [CommRing k] {σ : Type v}

theorem exp_cast_zero_of_base {p : ℕ}
    (A : Type*) [CommRing A] [Algebra k A] (hk : (p : k) = 0) : (p : A) = 0 := by
  rw [← map_natCast (algebraMap k A), hk, map_zero]

/-- Every ordinary derivation, regardless of nilpotence, kills the Frobenius image. -/
theorem exp_derivation_pow_zero {p : ℕ} [CharP k p] {A : Type*} [CommRing A] [Algebra k A]
    (D : Derivation k A A) (a : A) : D (a ^ p) = 0 := by
  rw [D.leibniz_pow, nsmul_eq_mul, exp_cast_zero_of_base A (CharP.cast_eq_zero k p), zero_mul]

theorem exp_power_not_constant [Nontrivial k] (i : σ) {n : ℕ} (hn : 0 < n)
    (c : k) : MvPolynomial.C c ≠ (MvPolynomial.X i : MvPolynomial σ k) ^ n := by
  intro he
  have h0 := congrArg (MvPolynomial.eval (fun _ => (0 : k))) he
  have h1 := congrArg (MvPolynomial.eval (fun _ => (1 : k))) he
  rw [MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X, zero_pow hn.ne'] at h0
  rw [MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X, one_pow] at h1
  exact zero_ne_one (h0.symm.trans h1)

theorem exp_frobenius_separation [Nontrivial k] {p : ℕ} [CharP k p]
    (hp : 0 < p) (i : σ) :
    (∀ D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k),
      D (MvPolynomial.X i ^ p) = 0) ∧
      MvPolynomial.X i ^ p ∉ ML_exp k (MvPolynomial σ k) := by
  refine ⟨fun D => exp_derivation_pow_zero D _, ?_⟩
  rw [ML_exp_polynomial_iff]
  exact fun ⟨c, h⟩ => exp_power_not_constant i hp c h

end ZariskiCancellationCharZeroDimThree
