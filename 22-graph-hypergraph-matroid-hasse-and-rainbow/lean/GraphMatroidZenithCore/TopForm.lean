import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPolynomial.Basic

namespace GraphMatroidZenith

open Finset MvPolynomial Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

noncomputable def topIndex (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℕ) : ι →₀ ℕ :=
  ∑ j : ι, Finsupp.single j (p - 1)

theorem topIndex_apply (p : ℕ) (i : ι) : topIndex ι p i = p - 1 := by
  simp only [topIndex, Finsupp.finsetSum_apply, Finsupp.single_apply, sum_ite_eq', mem_univ, ↓reduceIte]

noncomputable def rowForm (M : Matrix ι ι R) (i : ι) : MvPolynomial ι R :=
  ∑ j, C (M i j) * X j

noncomputable def topCoeff (p : ℕ) (M : Matrix ι ι R) : R :=
  (∏ i, rowForm M i ^ (p - 1)).coeff (topIndex ι p)

theorem topCoeff_one (p : ℕ) : topCoeff p (1 : Matrix ι ι R) = 1 := by
  have h (i : ι) : rowForm (1 : Matrix ι ι R) i = X i := by
    simp [rowForm, Matrix.one_apply, ite_mul]
  have he : topIndex ι p = Finsupp.indicator univ (fun _ _ => p - 1) := by
    ext i
    rw [topIndex_apply, Finsupp.indicator_of_mem (mem_univ i)]
  simp only [topCoeff, h]
  rw [coeff_prod_X_pow _ (fun _ => p - 1), ite_eq_left he]

theorem topCoeff_diagonal (p : ℕ) (d : ι → R) (M : Matrix ι ι R) :
    topCoeff p (diagonal d * M) = (diagonal d).det ^ (p - 1) * topCoeff p M := by
  have h (i : ι) : rowForm (diagonal d * M) i = C (d i) * rowForm M i := by
    simp only [rowForm, diagonal_mul, map_mul, Finset.mul_sum, mul_assoc]
  simp only [topCoeff, h, mul_pow, prod_mul_distrib, ← map_pow, ← map_prod,
    coeff_C_mul, det_diagonal, prod_pow]

variable {p : ℕ} [Fact p.Prime] [CharP R p]

theorem topCoeff_vanish (M : Matrix ι ι R) (j : ι) (P : MvPolynomial ι R) :
    (rowForm M j ^ p * P).coeff (topIndex ι p) = 0 := by
  have hp := (Fact.out : p.Prime).pos
  rw [rowForm, sum_pow_char, Finset.sum_mul, coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hi : ¬ Finsupp.single i p ≤ topIndex ι p := by
    intro h
    have h' := h i
    rw [Finsupp.single_eq_same, topIndex_apply] at h'
    omega
  rw [mul_pow, X_pow_eq_monomial, mul_assoc, ← map_pow, coeff_C_mul,
    coeff_monomial_mul', ite_eq_right hi, mul_zero]

theorem topCoeff_shear (M : Matrix ι ι R) (i j : ι) (hij : i ≠ j) (c : R) :
    topCoeff p (transvection i j c * M) = topCoeff p M := by
  have h (k : ι) (hk : k ≠ i) :
      rowForm (transvection i j c * M) k = rowForm M k := by
    simp only [rowForm, transvection_mul_apply_of_ne _ _ _ _ hk]
  have hi : rowForm (transvection i j c * M) i = rowForm M i + C c * rowForm M j := by
    simp only [rowForm, transvection_mul_apply_same, map_add, map_mul, add_mul, sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  have he : ∏ k ∈ univ.erase i, rowForm (transvection i j c * M) k ^ (p - 1) =
      ∏ k ∈ univ.erase i, rowForm M k ^ (p - 1) :=
    prod_congr rfl fun k hk => by rw [h k (mem_erase.mp hk).1]
  obtain ⟨Q,hQ⟩ := sub_dvd_pow_sub_pow (rowForm M i + C c * rowForm M j) (rowForm M i) (p - 1)
  rw [add_sub_cancel_left] at hQ
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have hp := Nat.sub_add_cancel (Fact.out : p.Prime).pos
  apply sub_eq_zero.mp
  unfold topCoeff
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _
    (fun k => rowForm M k ^ (p - 1)) (mem_univ i), he, hi, ← coeff_sub, ← sub_mul, hQ,
    ← mul_prod_erase _ _ hj]
  let S := ∏ k ∈ (univ.erase i).erase j, rowForm M k ^ (p - 1)
  have hd : C c * rowForm M j * Q * (rowForm M j ^ (p - 1) * S) =
      rowForm M j ^ p * (C c * Q * S) := by
    calc
      _ = rowForm M j ^ (p - 1 + 1) * (C c * Q * S) := by rw [pow_succ]; ac_rfl
      _ = _ := by rw [hp]
  rw [hd]
  exact topCoeff_vanish _ _ _

theorem topCoeff_field {K : Type*} [Field K] [CharP K p] (M : Matrix ι ι K) :
    M.det ^ (p - 1) = topCoeff p M := by
  have h : ∀ N, topCoeff p (M * N) = M.det ^ (p - 1) * topCoeff p N := by
    apply diagonal_transvection_induction
      (fun A => ∀ N, topCoeff p (A * N) = A.det ^ (p - 1) * topCoeff p N) M
    · exact fun d _ => topCoeff_diagonal p d
    · rintro ⟨i,j,hij,c⟩ N
      rw [TransvectionStruct.toMatrix_mk, topCoeff_shear N i j hij,
        det_transvection_of_ne i j hij, one_pow, one_mul]
    · intro A B ha hb N
      rw [Matrix.mul_assoc, ha, hb, det_mul, mul_pow, mul_assoc]
  simpa only [Matrix.mul_one, topCoeff_one, mul_one] using (h 1).symm

/-- Top coefficient of the row forms in characteristic p, also for polynomial entries. -/
theorem topForm [IsDomain R] (M : Matrix ι ι R) :
    M.det ^ (p - 1) = (∏ i : ι, (∑ j : ι, MvPolynomial.C (M i j) * MvPolynomial.X j)
      ^ (p - 1)).coeff (∑ j : ι, Finsupp.single j (p - 1)) := by
  let f := algebraMap R (FractionRing R)
  apply IsFractionRing.injective R (FractionRing R)
  rw [map_pow, RingHom.map_det, ← coeff_map]
  simp only [map_prod, map_pow, map_sum, map_mul, map_C, map_X]
  exact topCoeff_field (p := p) (f.mapMatrix M)

end GraphMatroidZenith
