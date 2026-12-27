import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.MvPolynomial.CommRing
import ListEdgeColoringPfaffianAndBurnsideSystems.LecGlynnRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Glynn

variable {I R : Type} [Fintype I] [CommRing R] {p : ℕ} [Fact p.Prime]

theorem exceeds_target (i : I) :
    ¬ Finsupp.single i p ≤ target I p := by
  intro h
  have hi := h i
  rw [Finsupp.single_eq_same, target_apply] at hi
  have hp := (Fact.out : p.Prime).pos
  omega

theorem kill_power (i : I) (Q : MvPolynomial I R) :
    (MvPolynomial.X i ^ p * Q).coeff (target I p) = 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul',
    ite_eq_right (exceeds_target i)]

/-- Frobenius sends a linear form to a sum of pure powers, all beyond
the target. This is the truncation used in the transvection argument. -/
theorem kill_linear [CharP R p] (M : Matrix I I R) (i : I) (Q : MvPolynomial I R) :
    (linear M i ^ p * Q).coeff (target I p) = 0 := by
  rw [linear, sum_pow_char p, Finset.sum_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [mul_pow, mul_assoc, ← map_pow, MvPolynomial.coeff_C_mul, kill_power, mul_zero]

theorem kill_multiple [CharP R p] (M : Matrix I I R) (i : I) {Q : MvPolynomial I R}
    (h : linear M i ^ p ∣ Q) : Q.coeff (target I p) = 0 := by
  obtain ⟨A, rfl⟩ := h
  exact kill_linear M i A

variable [DecidableEq I]

theorem transvection_multiple (M : Matrix I I R) (i j : I) (hne : i ≠ j) (a : R) :
    linear M j ^ p ∣ rows p (Matrix.transvection i j a * M) - rows p M := by
  let S := (Finset.univ : Finset I).erase i
  have hi : (∏ k ∈ S, linear (Matrix.transvection i j a * M) k ^ (p - 1)) =
      ∏ k ∈ S, linear M k ^ (p - 1) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [linear_unchanged _ _ _ _ _ (Finset.mem_erase.mp hk).1]
  have hj : linear M j ^ (p - 1) ∣ ∏ k ∈ S, linear M k ^ (p - 1) :=
    Finset.dvd_prod_of_mem (fun k => linear M k ^ (p - 1))
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩)
  have hk : linear M j ∣ linear (Matrix.transvection i j a * M) i - linear M i := by
    rw [linear_transvection, add_sub_cancel_left]
    exact dvd_mul_left _ _
  have hd := hk.trans (sub_dvd_pow_sub_pow _ _ (p - 1))
  have h := mul_dvd_mul hd hj
  rw [← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).pos] at h
  unfold rows
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hi,
    ← Finset.mul_prod_erase _ (fun k => linear M k ^ (p - 1)) (Finset.mem_univ i),
    ← sub_mul]
  exact h

theorem extract_transvection [CharP R p] (M : Matrix I I R) (i j : I)
    (hne : i ≠ j) (a : R) :
    extract p (Matrix.transvection i j a * M) = extract p M := by
  have h := kill_multiple M j (transvection_multiple (p := p) M i j hne a)
  rw [MvPolynomial.coeff_sub, sub_eq_zero] at h
  exact h

end Lec.Glynn
