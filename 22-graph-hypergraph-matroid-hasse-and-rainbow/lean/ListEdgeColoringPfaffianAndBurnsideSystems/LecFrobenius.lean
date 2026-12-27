import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignPfaffian
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

variable {E R : Type} [Fintype E] [DecidableEq E] [CommRing R] [Nontrivial R]

noncomputable def affineShift (w : E → R) : MvPolynomial E R →+* MvPolynomial E R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun e => MvPolynomial.X e + MvPolynomial.C (w e))

/-- Translation cannot raise an exponent in a monomial. -/
theorem shift_degree (w : E → R) (m : E →₀ ℕ) (r : R) (i : E) :
    MvPolynomial.degreeOf i (affineShift w (MvPolynomial.monomial m r)) ≤ m i := by
  rw [affineShift, MvPolynomial.eval₂Hom_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  apply (MvPolynomial.degreeOf_mul_le _ _ _).trans
  rw [MvPolynomial.degreeOf_C, zero_add]
  apply (MvPolynomial.degreeOf_prod_le _ _ _).trans
  calc
    _ ≤ ∑ j : E, (if i = j then m j else 0) := by
      refine Finset.sum_le_sum fun j _ => ?_
      apply (MvPolynomial.degreeOf_pow_le _ _ _).trans
      apply (Nat.mul_le_mul_left _ (MvPolynomial.degreeOf_add_le _ _ _)).trans
      rw [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_C]
      split <;> simp
    _ = m i := by simp

omit [DecidableEq E] in
theorem squarefree_degree :
    (Sign.squarefree E).degree = Fintype.card E := by
  simp [Finsupp.degree_eq_sum]

theorem shift_top (w : E → R) (Q : MvPolynomial E R)
    (hd : Q.totalDegree ≤ Fintype.card E)
    (h : (affineShift w Q).coeff (Sign.squarefree E) ≠ 0) :
    Q.coeff (Sign.squarefree E) ≠ 0 := by
  rw [MvPolynomial.as_sum Q, map_sum, MvPolynomial.coeff_sum] at h
  obtain ⟨m, hm, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hle : Sign.squarefree E ≤ m := fun i =>
    (MvPolynomial.le_degreeOf_of_mem_support i
      (MvPolynomial.mem_support_iff.mpr hterm)).trans (shift_degree w m _ i)
  have he : Sign.squarefree E = m := by
    by_contra hn
    have hlt := Finsupp.degree_strictMono (lt_of_le_of_ne hle hn)
    rw [squarefree_degree] at hlt
    exact hlt.not_ge ((MvPolynomial.le_totalDegree hm).trans hd)
  rw [he]
  exact MvPolynomial.mem_support_iff.mp hm

variable {p : ℕ} [Fact p.Prime]

omit [DecidableEq E] in
theorem squarefree_frob (A B : MvPolynomial E (ZMod p))
    (h : (A ^ p * B).coeff (Sign.squarefree E) ≠ 0) :
    B.coeff (Sign.squarefree E) ≠ 0 := by
  rw [MvPolynomial.as_sum A, sum_pow_char p, Finset.sum_mul, MvPolynomial.coeff_sum] at h
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [MvPolynomial.monomial_pow, MvPolynomial.coeff_monomial_mul'] at hm
  split at hm
  · rename_i hle
    have he : m = 0 := by
      ext i
      have hi := hle i
      rw [Finsupp.smul_apply, smul_eq_mul, Sign.squarefree_apply] at hi
      rw [Finsupp.zero_apply]
      by_contra hn
      have hge := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hn)
      have := (Fact.out : p.Prime).two_le
      omega
    rw [he, smul_zero, tsub_zero] at hm
    exact right_ne_zero_of_mul hm
  contradiction

theorem frobenius_shift (P : MvPolynomial E (ZMod p)) (w : E → ZMod p)
    (hd : (P ^ (p - 2)).totalDegree ≤ Fintype.card E)
    (h : ((MvPolynomial.eval₂Hom MvPolynomial.C
      (fun e => MvPolynomial.X e + MvPolynomial.C (w e)) (P ^ 2)) ^ (p - 1)).coeff
        (Sign.squarefree E) ≠ 0) :
    (P ^ (p - 2)).coeff (Sign.squarefree E) ≠ 0 := by
  apply shift_top w _ hd
  apply squarefree_frob (affineShift w P)
  rw [map_pow, ← pow_add, show p + (p - 2) = 2 * (p - 1) by
    have := (Fact.out : p.Prime).two_le
    omega, pow_mul, ← map_pow]
  exact h

end Lec
