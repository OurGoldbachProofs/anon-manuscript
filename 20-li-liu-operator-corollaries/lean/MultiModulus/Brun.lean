import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MultiModulus

/-- Partial inclusion-exclusion on one disjoint block of primes. -/
theorem partialBinomial (n k : ℕ) :
    (∑ j ∈ Finset.range (k+1), (-1:ℤ)^j * ((n+1).choose j : ℤ)) =
    (-1:ℤ)^k * (n.choose k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

theorem brunBlock (n k : ℕ) :
    0 ≤ ∑ j ∈ Finset.range (2*k+1), (-1:ℤ)^j * (n.choose j : ℤ) := by
  cases n with
  | zero =>
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp
    · intro b _ hb
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  | succ n =>
    rw [partialBinomial, pow_mul]
    norm_num

theorem brunKill (n k : ℕ) (hn : 1 ≤ n) (hk : n ≤ 2*k) :
    (∑ j ∈ Finset.range (2*k+1), (-1:ℤ)^j * (n.choose j : ℤ)) = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [partialBinomial, Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- Exact doubling subtraction on a progression index t. -/
theorem doubleCoeff (D : Finset ℕ) (c : ℕ → ℝ) (t : ℕ) :
    (∑ d ∈ D, ((if d ∣ t then c d else 0) - (if 2*d ∣ t then c d else 0))) =
    (∑ d ∈ D, if d ∣ t then c d else 0) -
    if 2 ∣ t then (∑ d ∈ D, if d ∣ t / 2 then c d else 0) else 0 := by
  rw [Finset.sum_sub_distrib]
  by_cases ht : 2 ∣ t
  · obtain ⟨v, rfl⟩ := ht
    simp [Nat.mul_dvd_mul_iff_left]
  · have hx (d : ℕ) : ¬ 2*d ∣ t := fun h => ht (dvd_trans (dvd_mul_right 2 d) h)
    simp [ht, hx]

/-- Schur with a separate column: the two inputs are the row and column
    estimates for the diffuse nonnegative matrix and a column square bound. -/
theorem schurColumn {ι : Type} (s : Finset ι) (b : ι → ι → ℝ)
    (x y z : ι → ℝ) (c R T : ℝ)
    (hb : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ b i j)
    (hr : ∀ i ∈ s, ∑ j ∈ s, b i j ≤ R)
    (hc : ∀ j ∈ s, ∑ i ∈ s, b i j ≤ R)
    (hx : ∑ i ∈ s, x i ^ 2 ≤ 1) (hy : ∑ i ∈ s, y i ^ 2 ≤ 1)
    (hz : ∑ i ∈ s, z i ^ 2 ≤ T^2) (hc1 : c^2 ≤ 1)
    (hR : 0 ≤ R) (hT : 0 ≤ T) :
    (∑ i ∈ s, ∑ j ∈ s, b i j * x i * y j) +
    c*(∑ i ∈ s, z i*x i) ≤ R+T := by
  have hr' : (∑ i ∈ s, ∑ j ∈ s, b i j*x i^2) ≤ R := by
    simp_rw [← Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (hr i hi) (sq_nonneg (x i))) ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right hR hx
  have hc' : (∑ i ∈ s, ∑ j ∈ s, b i j*y j^2) ≤ R := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (hc j hj) (sq_nonneg (y j))) ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right hR hy
  have pair : (∑ i ∈ s, ∑ j ∈ s, b i j*x i*y j) ≤ R := by
    have h : (∑ i ∈ s, ∑ j ∈ s, 2*(b i j*x i*y j)) ≤
        ∑ i ∈ s, ∑ j ∈ s, (b i j*x i^2 + b i j*y j^2) := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      linarith only [mul_nonneg (hb i hi j hj) (sq_nonneg (x i - y j))]
    simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h
    linarith
  apply add_le_add pair
  have sq : (c*(∑ i ∈ s, z i*x i))^2 ≤ T^2 := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) hc1).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq s z x).trans
        ((mul_le_of_le_one_right (Finset.sum_nonneg fun i _ => sq_nonneg (z i)) hx).trans hz))
  exact le_of_sq_le_sq sq hT

end MultiModulus
#print axioms MultiModulus.partialBinomial
#print axioms MultiModulus.brunBlock
#print axioms MultiModulus.brunKill
#print axioms MultiModulus.doubleCoeff
#print axioms MultiModulus.schurColumn
