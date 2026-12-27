import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.CharP.Algebra

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Glynn

variable {I R : Type} [Fintype I] [CommRing R]

noncomputable def target (I : Type) [Fintype I] (p : ℕ) : I →₀ ℕ :=
  Finsupp.indicator Finset.univ (fun _ _ => p - 1)

@[simp] theorem target_apply (p : ℕ) (i : I) : target I p i = p - 1 := by
  exact Finsupp.indicator_of_mem (Finset.mem_univ i) (fun _ _ => p - 1)

noncomputable def linear (M : Matrix I I R) (i : I) : MvPolynomial I R :=
  ∑ j, MvPolynomial.C (M i j) * MvPolynomial.X j

noncomputable def rows (p : ℕ) (M : Matrix I I R) : MvPolynomial I R :=
  ∏ i, (linear M i) ^ (p - 1)

noncomputable def extract (p : ℕ) (M : Matrix I I R) : R :=
  (rows p M).coeff (target I p)

variable [DecidableEq I]

theorem linear_one (i : I) :
    linear (1 : Matrix I I R) i = MvPolynomial.X i := by
  simp [linear, Matrix.one_apply]

theorem extract_one (p : ℕ) : extract p (1 : Matrix I I R) = 1 := by
  simp only [extract, rows, linear_one]
  rw [MvPolynomial.coeff_prod_X_pow _ (fun _ => p - 1) _]
  simp [target]

theorem linear_diag (M : Matrix I I R) (a : I → R) (i : I) :
    linear (Matrix.diagonal a * M) i = MvPolynomial.C (a i) * linear M i := by
  simp only [linear, Matrix.diagonal_mul, Finset.mul_sum, map_mul, mul_assoc]

theorem extract_diag (p : ℕ) (M : Matrix I I R) (a : I → R) :
    extract p (Matrix.diagonal a * M) =
      (Matrix.diagonal a).det ^ (p - 1) * extract p M := by
  simp only [extract, rows, linear_diag, Matrix.det_diagonal, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow, ← map_prod, ← map_pow, MvPolynomial.coeff_C_mul]

theorem linear_transvection (M : Matrix I I R) (i j : I) (a : R) :
    linear (Matrix.transvection i j a * M) i =
    linear M i + MvPolynomial.C a * linear M j := by
  simp only [linear, Matrix.transvection_mul_apply_same, map_add, map_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, Finset.mul_sum]

theorem linear_unchanged (M : Matrix I I R) (i j k : I) (a : R) (hk : k ≠ i) :
    linear (Matrix.transvection i j a * M) k = linear M k := by
  simp only [linear, Matrix.transvection_mul_apply_of_ne i j k _ hk]

end Lec.Glynn
