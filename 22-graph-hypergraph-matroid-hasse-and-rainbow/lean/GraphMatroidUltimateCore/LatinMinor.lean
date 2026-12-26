import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! Cofactor identities for the Euler tour replacement. -/

namespace GraphMatroidUltimate

open Matrix Finset

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

theorem latinCofactor_rows (A : Matrix ι ι R) (a : ι) :
    A.det = ∑ j, A.adjugate a j * ∑ i, A j i := by
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  simp_rw [← Matrix.mul_apply, Matrix.adjugate_mul]
  simp [Matrix.one_apply]

theorem latinCofactor_cols (A : Matrix ι ι R) (a : ι) (r : R)
    (hc : ∀ j, ∑ i, A i j = r) :
    A.det = r * ∑ j, A.adjugate j a := by
  have h := latinCofactor_rows A.transpose a
  rw [Matrix.det_transpose, ← Matrix.adjugate_transpose] at h
  simp only [Matrix.transpose_apply, hc, ← Finset.sum_mul] at h
  exact h.trans (mul_comm _ _)

/-- Equal cofactors along a fixed deleted row, over a general commutative ring. -/
theorem latinCofactor_eq (A : Matrix ι ι R) (hr : ∀ i, ∑ j, A i j = 0)
    (a b d : ι) : A.adjugate b a = A.adjugate d a := by
  let B := A.updateRow a (Pi.single b 1)
  have hb (i : ι) : ∑ j, B i j = if i = a then 1 else 0 := by
    by_cases h : i = a
    · simp [B, h, Pi.single_apply]
    · simp [B, hr, h]
  have hf := latinCofactor_rows B d
  simp only [hb, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] at hf
  rw [Matrix.adjugate_apply A b a]
  simpa only [B, Matrix.adjugate_apply, Matrix.updateRow_idem] using hf

/-- The determinant equals n times one cofactor times the degree, to second order. -/
theorem latinMinor_mod (p : ℕ) (A : Matrix ι ι ℤ) (a : ι)
    (hr : ∀ i, ∑ j, A i j = p) (hc : ∀ j, ∑ i, A i j = p) :
    (p : ℤ) ^ 2 ∣ A.det - p * (Fintype.card ι : ℤ) * A.adjugate a a := by
  let h := Int.castRingHom (ZMod p)
  have hrow (i : ι) : ∑ j, h.mapMatrix A i j = 0 := by
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ← map_sum, hr, map_natCast,
      ZMod.natCast_self]
  have he (j : ι) : h (A.adjugate j a) = h (A.adjugate a a) := by
    have hj := latinCofactor_eq _ hrow a j a
    rw [← h.map_adjugate] at hj
    exact hj
  have hd : (p : ℤ) ∣ (∑ j, A.adjugate j a) - (Fintype.card ι : ℤ) * A.adjugate a a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change h _ = _
    simp only [map_sub, map_sum, map_mul, map_natCast, he, sum_const, card_univ, nsmul_eq_mul,
      sub_self]
  rw [latinCofactor_cols A a p hc, mul_assoc, ← mul_sub, sq]
  exact mul_dvd_mul_left _ hd

/-- A choice-free comparison of the rooted tree determinant with the full matrix.
The normalization is cleared of denominators. -/
theorem latinTour_mod (p : ℕ) (A : Matrix ι ι ℤ) (a : ι)
    (hr : ∀ i, ∑ j, A i j = p) (hc : ∀ j, ∑ i, A i j = p)
    (ho : Odd (Fintype.card ι - 1)) :
    (p : ℤ) ^ 2 ∣ A.det + p * (Fintype.card ι : ℤ) *
      (((p : ℤ) • (1 : Matrix ι ι ℤ) - A).adjugate a a) := by
  let L := (p : ℤ) • (1 : Matrix ι ι ℤ) - A
  let h := Int.castRingHom (ZMod p)
  have hm : h.mapMatrix L = (-1 : ZMod p) • h.mapMatrix A := by
    ext i j
    simp only [L, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, map_natCast, ZMod.natCast_self,
      zero_mul, zero_sub, neg_one_mul]
  have hh : h (L.adjugate a a) = -h (A.adjugate a a) := by
    have hh := congrArg (fun M => M a a) (h.map_adjugate L)
    rw [hm, adjugate_smul, ho.neg_one_pow, ← h.map_adjugate] at hh
    simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, neg_one_smul, Matrix.neg_apply] using hh
  have hd : (p : ℤ) ∣ A.adjugate a a + L.adjugate a a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change h _ = _
    rw [map_add, hh, add_neg_cancel]
  have hi := latinMinor_mod p A a hr hc
  have hj : (p : ℤ) ^ 2 ∣ (p : ℤ) * Fintype.card ι * (A.adjugate a a + L.adjugate a a) := by
    rw [sq, mul_assoc]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hd _)
  convert dvd_add hi hj using 1
  dsimp [L]
  ring

end GraphMatroidUltimate
