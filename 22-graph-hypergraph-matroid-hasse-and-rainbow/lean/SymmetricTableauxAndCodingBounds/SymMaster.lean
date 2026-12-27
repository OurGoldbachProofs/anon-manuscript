module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Master

open Finset MvPowerSeries

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
variable (A : Matrix ι ι R)

def form (i : ι) : (MvPowerSeries ι R) := ∑ j, C (A i j) * X j

def denom : Matrix ι ι (MvPowerSeries ι R) := 1 - Matrix.diagonal X * A.map C

def series : (MvPowerSeries ι R) := fun k => coeff k (∏ i, form A i ^ k i)

def entry (i j : ι) (n : ℕ) : (MvPowerSeries ι R) :=
  (if i = j then form A i ^ n else 0) - C (A i j) * (X i * form A i ^ (n-1))

def transfer (k : ι →₀ ℕ) : Matrix ι ι (MvPowerSeries ι R) := Matrix.of fun i j => entry A i j (k i)

lemma coeff_shift {ι R : Type*} [CommRing R] (i : ι) (k : ι →₀ ℕ) (p : MvPowerSeries ι R) :
    coeff k (X i * p) =
      if 1 ≤ k i then coeff (k - Finsupp.single i 1) p else 0 := by
  simp only [X, coeff_monomial_mul, Finsupp.single_le_iff, one_mul]

lemma row_transfer (k : ι →₀ ℕ) (i j : ι) (f g : (MvPowerSeries ι R))
    (h : coeff k f = coeff k (form A i ^ k i * g))
    (h' : 1 ≤ k i → coeff (k - Finsupp.single i 1) f =
      coeff (k - Finsupp.single i 1) (form A i ^ (k i - 1) * g)) :
    coeff k (denom A i j * f) = coeff k (entry A i j (k i) * g) := by
  have aux : coeff k (X i * C (A i j) * f) =
      coeff k (C (A i j) * (X i * form A i ^ (k i-1)) * g) := by
    rw [mul_comm (X i), mul_assoc, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul,
      coeff_shift, coeff_shift]
    split
    · next hi => rw [h' hi]
    · rfl
  simp only [denom, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_mul, Matrix.map_apply,
    entry, sub_mul, map_sub, aux]
  split <;> simp [h]

def factor (σ : ι → ι) (s : Finset ι) (i : ι) (n : ℕ) :=
  if i ∈ s then entry A i (σ i) n else form A i ^ n

lemma expand_rows (σ : ι → ι) (s : Finset ι) (k : ι →₀ ℕ) :
    coeff k ((∏ i ∈ s, denom A i (σ i)) * series A) =
      coeff k (∏ i, factor A σ s i (k i)) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [prod_empty, one_mul]
    simp only [factor, notMem_empty, ↓reduceIte]
    rfl
  | @insert i s hi ih =>
    let g := ∏ j ∈ univ.erase i, factor A σ s j (k j)
    have e : (∏ j, factor A σ (insert i s) j (k j)) = entry A i (σ i) (k i) * g := by
      rw [← mul_prod_erase _ _ (mem_univ i)]
      have he : factor A σ (insert i s) i (k i) = entry A i (σ i) (k i) := by simp [factor]
      rw [he]
      congr 1
      exact prod_congr rfl fun j hj => by simp [factor, (mem_erase.mp hj).1]
    rw [prod_insert hi, mul_assoc, e]
    apply row_transfer
    · rw [ih, ← mul_prod_erase _ _ (mem_univ i)]
      simp [factor, hi, g]
    · intro _
      rw [ih, ← mul_prod_erase _ _ (mem_univ i)]
      have hn : (k - Finsupp.single i 1 : ι →₀ ℕ) i = k i - 1 := by simp
      rw [hn, show factor A σ s i (k i - 1) = form A i ^ (k i-1) by simp [factor, hi]]
      congr 1
      apply congrArg (form A i ^ (k i - 1) * ·)
      unfold g
      refine prod_congr rfl fun j hj => ?_
      simp [Finsupp.single_eq_of_ne (mem_erase.mp hj).1]

theorem coefficient_transfer (k : ι →₀ ℕ) :
    coeff k ((denom A).det * series A) = coeff k (transfer A k).det := by
  rw [← Matrix.det_transpose, ← Matrix.det_transpose (transfer A k),
    Matrix.det_apply', Matrix.det_apply', sum_mul, map_sum, map_sum]
  refine sum_congr rfl fun σ _ => ?_
  have h := expand_rows A σ univ k
  simp only [factor, mem_univ, ↓reduceIte] at h
  simp only [Matrix.transpose_apply, mul_assoc, transfer, Matrix.of_apply]
  rw [← map_intCast (C (σ := ι) (R := R)), coeff_C_mul, coeff_C_mul, h]

/-- The rows with zero exponent need no cancellation. Their residual is
divisible by the variable missing from the requested coefficient. -/
theorem action (k : ι →₀ ℕ) (j : ι) :
    ((transfer A k).mulVec X) j =
    X j * (form A j ^ k j - form A j ^ (k j-1) * form A j) := by
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, transfer, Matrix.of_apply,
    entry, sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
  conv_rhs =>
    rw [mul_sub, ← mul_assoc, show form A j = ∑ i, C (A j i) * X i from rfl]
  rw [mul_comm (X j) ((∑ i, C (A j i) * X i) ^ k j)]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold form
  ac_rfl

theorem vanishes (k : ι →₀ ℕ) (hk : k ≠ 0) :
    coeff k (transfer A k).det = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hk (Finsupp.ext h)
  let B := transfer A k
  have h : B.adjugate.mulVec (B.mulVec X) i = X i * B.det := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  have hh := congrArg (coeff (Finsupp.single i 1 + k)) h
  rw [show X i = (monomial (Finsupp.single i 1) 1 : (MvPowerSeries ι R)) from rfl,
    coeff_add_monomial_mul, one_mul] at hh
  rw [← show coeff _ _ = coeff k (transfer A k).det from hh]
  rw [Matrix.mulVec_apply, dotProduct, map_sum]
  apply sum_eq_zero
  intro j _
  rw [show B = transfer A k from rfl, action]
  by_cases hj : k j = 0
  · have ne : j ≠ i := fun h => hi (h ▸ hj)
    rw [mul_left_comm, coeff_shift]
    simp [Finsupp.single_eq_of_ne ne, hj]
  · rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj), sub_self,
      mul_zero, mul_zero, map_zero]

lemma unit_constant : constantCoeff (denom A).det = 1 := by
  rw [RingHom.map_det]
  have h : (denom A).map (constantCoeff (R := R)) = 1 := by
    ext i j
    simp [denom, Matrix.diagonal_mul, Matrix.one_apply, apply_ite constantCoeff]
  exact (congrArg Matrix.det h).trans Matrix.det_one

theorem master_product : (denom A).det * series A = 1 := by
  apply MvPowerSeries.ext
  intro k
  by_cases hk : k = 0
  · subst k
    have h : constantCoeff (series A) = 1 := by
      change coeff (0 : ι →₀ ℕ) (∏ i, form A i ^ (0 : ι →₀ ℕ) i) = 1
      simp
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, unit_constant, h, one_mul, coeff_zero_one]
  rw [coefficient_transfer, vanishes A k hk, coeff_one, ite_eq_right hk]

/-- MacMahon's master theorem. The inverse with prescribed unit constant
works also over rings of positive characteristic and rings with zero divisors. -/
theorem macmahon (k : ι →₀ ℕ) :
    coeff k (∏ i, (∑ j, C (A i j) * X j) ^ k i) =
    coeff k (invOfUnit (1 - Matrix.diagonal X * A.map C).det 1) := by
  have h : series A = invOfUnit (denom A).det 1 := by
    rw [← one_mul (series A), ← invOfUnit_mul (denom A).det 1 (unit_constant A),
      mul_assoc, master_product, mul_one]
  change coeff k (series A) = _
  rw [h]
  rfl

theorem macmahon_tuple (k : ι → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm k) (∏ i, (∑ j, C (A i j) * X j) ^ k i) =
    coeff (Finsupp.equivFunOnFinite.symm k) (invOfUnit (1 - Matrix.diagonal X * A.map C).det 1) := by
  simpa using macmahon A (Finsupp.equivFunOnFinite.symm k)

end SymmetricTableauxAndCodingBounds.Master
