import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignPfaffian
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Nat.Factorial.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Apolar

variable {I R : Type} [Fintype I] [CommRing R]

/-- The value of one falling-factorial term, without any denominators. -/
def falling (n d : ℕ) (b : R) : R := (n.descFactorial d : R) * b ^ (n - d)

theorem falling_step (n d : ℕ) (b : R) :
    falling n (d + 1) b = n * falling (n - 1) d b := by
  cases n with
  | zero => simp [falling]
  | succ n =>
    unfold falling
    rw [Nat.succ_descFactorial_succ, Nat.succ_sub_succ, Nat.add_sub_cancel,
      Nat.cast_mul, mul_assoc]

noncomputable def value (n : I → ℕ) (b : I → R) (d : I →₀ ℕ) : R :=
  ∏ i, falling (n i) (d i) (b i)

/-- The apolar functional applied to a polynomial in the row markers. -/
noncomputable def pair (n : I → ℕ) (b : I → R) : MvPolynomial I R →ₗ[R] R :=
  ((Finsupp.lift R R (I →₀ ℕ)) (value n b)).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

theorem pair_monomial (n : I → ℕ) (b : I → R) (d : I →₀ ℕ) (r : R) :
    pair n b (MvPolynomial.monomial d r) = r * value n b d := by
  change Finsupp.sum (Finsupp.single d r) (fun k a => a • value n b k) = _
  rw [Finsupp.sum_single_index (by simp), smul_eq_mul]

theorem pair_C (n : I → ℕ) (b : I → R) (r : R) (P : MvPolynomial I R) :
    pair n b (MvPolynomial.C r * P) = r * pair n b P := by
  rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

theorem pair_one (n : I → ℕ) (b : I → R) :
    pair n b 1 = ∏ i, b i ^ n i := by
  have h := pair_monomial n b 0 1
  simpa [MvPolynomial.monomial_zero', value, falling] using h

variable [DecidableEq I]

def predAt (n : I → ℕ) (i : I) : I → ℕ := Function.update n i (n i - 1)

theorem value_step (n : I → ℕ) (b : I → R) (d : I →₀ ℕ) (i : I) :
    value n b (Finsupp.single i 1 + d) = n i * value (predAt n i) b d := by
  unfold value
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => falling (predAt n i j) (d j) (b j))
      (Finset.mem_univ i)]
  rw [Finsupp.add_apply, Finsupp.single_eq_same, add_comm 1, falling_step, mul_assoc]
  congr 1
  rw [show predAt n i i = n i - 1 by simp [predAt]]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne := (Finset.mem_erase.mp hj).1
  simp [predAt, hne]

theorem pair_X (n : I → ℕ) (b : I → R) (i : I) (P : MvPolynomial I R) :
    pair n b (MvPolynomial.X i * P) = n i * pair (predAt n i) b P := by
  induction P using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [show (MvPolynomial.X i : MvPolynomial I R) =
          MvPolynomial.monomial (Finsupp.single i 1) 1 by
            rw [← MvPolynomial.X_pow_eq_monomial, pow_one],
        MvPolynomial.monomial_mul_monomial, one_mul, pair_monomial, value_step,
        pair_monomial, mul_left_comm]
  | add P Q hP hQ => rw [mul_add, map_add, map_add, hP, hQ, mul_add]

theorem pair_product (n : I → ℕ) (b : I → R) (j : I → ℕ) :
    pair n b (∏ i, MvPolynomial.X i ^ j i) =
      ∏ i, ((n i).descFactorial (j i) : R) * b i ^ (n i - j i) := by
  simp only [MvPolynomial.X_pow_eq_monomial]
  rw [← MvPolynomial.monomial_sum_one, pair_monomial, one_mul]
  simp [value, falling, Finsupp.finsetSum_apply, Finsupp.single_apply]

end Lec.Apolar
