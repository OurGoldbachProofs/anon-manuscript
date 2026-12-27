module

public import CharTwoPadicLittlewoodNumberWalls.PlwTransferSeries
public import Mathlib.RingTheory.HahnSeries.Summable

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace Plw

variable {K : Type*} [Field K]
variable (P : Polynomial K) (hP : 0 < P.natDegree) (S : ℕ → K)

theorem infinity_leading :
    (atInfinity P).coeff (-(P.natDegree : ℤ)) = P.leadingCoeff := by
  conv_lhs => lhs; arg 2; rw [P.as_sum_range_C_mul_X_pow]
  rw [map_sum, HahnSeries.coeff_sum,
    Finset.sum_eq_single_of_mem P.natDegree (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · rw [infinity_monomial, HahnSeries.coeff_single_same, Polynomial.coeff_natDegree]
  intro b _ hne
  rw [infinity_monomial, HahnSeries.coeff_single_of_ne (by omega)]

theorem infinity_above_degree {z : ℤ} (hz : z < -(P.natDegree : ℤ)) :
    (atInfinity P).coeff z = 0 := by
  conv_lhs => lhs; arg 2; rw [P.as_sum_range_C_mul_X_pow]
  rw [map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun b hb => ?_
  have := Finset.mem_range.mp hb
  rw [infinity_monomial, HahnSeries.coeff_single_of_ne (by omega)]

theorem infinity_ne_zero (h : P ≠ 0) : atInfinity P ≠ 0 :=
  HahnSeries.ne_zero_of_coeff_ne_zero
    ((infinity_leading P).trans_ne (Polynomial.leadingCoeff_ne_zero.mpr h))

theorem infinity_order (h : P ≠ 0) :
    (atInfinity P).order = -(P.natDegree : ℤ) := by
  apply le_antisymm
  · exact HahnSeries.order_le_of_coeff_ne_zero
      ((infinity_leading P).trans_ne (Polynomial.leadingCoeff_ne_zero.mpr h))
  by_contra! hlt
  exact infinity_ne_zero P h (HahnSeries.coeff_order_eq_zero.mp (infinity_above_degree P hlt))

theorem inverse_order (h : P ≠ 0) :
    ((atInfinity P)⁻¹).order = (P.natDegree : ℤ) := by
  have hp := infinity_ne_zero P h
  have he := HahnSeries.order_mul hp (inv_ne_zero hp)
  rw [mul_inv_cancel₀ hp, HahnSeries.order_one, infinity_order P h] at he
  omega

include hP in
theorem inverse_power_cutoff (Y : HahnSeries ℤ K) (hy : 0 ≤ Y.order)
    {z : ℤ} {n : ℕ} (hz : z < (n : ℤ)) :
    ((atInfinity P)⁻¹ ^ n * Y).coeff z = 0 := by
  by_cases h : Y = 0
  · rw [h, mul_zero, HahnSeries.coeff_zero]
  have hp := positiveDegree_ne_zero hP
  have hu := pow_ne_zero n (inv_ne_zero (infinity_ne_zero P hp))
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul hu h, HahnSeries.order_pow, inverse_order P hp, nsmul_eq_mul]
  have hn : (n : ℤ) ≤ n * (P.natDegree : ℤ) :=
    le_mul_of_one_le_right (by omega) (by omega)
  omega

include hP in
theorem digit_support {z : ℤ} {n : ℕ}
    (hz : ((atInfinity P)⁻¹ ^ (n+1) * HahnSeries.C (S n)).coeff z ≠ 0) :
    (n : ℤ) < z := by
  by_contra! h
  exact hz (inverse_power_cutoff P hP _ (le_of_eq HahnSeries.order_C.symm) (by omega))

/-- The family with n-th term S n / P^(n+1), formally summable at infinity. -/
def digitsAtInfinity (h : 0 < P.natDegree) (A : ℕ → K) : HahnSeries.SummableFamily ℤ K ℕ where
  toFun n := (atInfinity P)⁻¹ ^ (n+1) * HahnSeries.C (A n)
  isPWO_iUnion_support' := by
    apply Set.IsWF.isPWO
    apply BddBelow.isWF
    refine ⟨0, fun z hz => ?_⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
    have := digit_support P h A (n := n) ((HahnSeries.mem_support _ z).mp hn)
    omega
  finite_co_support' z := by
    refine (Finset.finite_toSet (Finset.range z.toNat)).subset ?_
    intro n hn
    have := digit_support P h A (n := n) (z := z) hn
    exact Finset.mem_range.mpr (by omega)

theorem truncated_substitution (N : ℕ) :
    fractionalSeries (substituted P hP S) =
      (∑ n ∈ Finset.range N, digitsAtInfinity P hP S n) +
        (atInfinity P)⁻¹ ^ N *
          fractionalSeries (substituted P hP (fun i => S (i+N))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hs := substitution_law P hP (fun i => S (i+N))
    simp only [Nat.zero_add, Nat.add_right_comm _ 1 N, Nat.add_assoc] at hs
    have hx := inv_mul_cancel_left₀ (infinity_ne_zero P (positiveDegree_ne_zero hP))
      (fractionalSeries (substituted P hP (fun i => S (i+N))))
    rw [hs] at hx
    have ht : digitsAtInfinity P hP S N =
        (atInfinity P)⁻¹ ^ (N+1) * HahnSeries.C (S N) := rfl
    rw [ih, ← hx, Finset.sum_range_succ, ht, pow_succ, ← mul_assoc, mul_add, add_assoc]

theorem fractional_order_nonneg (L : Polynomial K →ₗ[K] K) :
    0 ≤ (fractionalSeries L).order := by
  by_contra! h
  have hz := HahnSeries.coeff_order_eq_zero.mp (fractional_nonpos _ h.le)
  rw [hz, HahnSeries.order_zero] at h
  exact (lt_irrefl _ h)

/-- Identification as the full formal sum, including nonmonic P. -/
theorem formal_substitution :
    (digitsAtInfinity P hP S).hsum = fractionalSeries (substituted P hP S) := by
  apply HahnSeries.ext
  funext z
  have hs : {i | (digitsAtInfinity P hP S i).coeff z ≠ 0} ⊆
      (Finset.range (z.toNat+1) : Set ℕ) := by
    intro n hn
    have := digit_support P hP S (n := n) (z := z) hn
    exact Finset.mem_range.mpr (by omega)
  rw [HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset hs,
    truncated_substitution P hP S (z.toNat+1), HahnSeries.coeff_add,
    inverse_power_cutoff P hP _ (fractional_order_nonneg _) (by omega),
    add_zero, HahnSeries.coeff_sum]

/-- Exact transfer for the actual Laurent sum and P-adic multiplicity. -/
theorem robertson_formal (C : ℕ) :
    exponentBound P (digitsAtInfinity P hP S).hsum C ↔ Bounded S (C / P.natDegree) := by
  rw [formal_substitution, robertson_exponent]

/-- Every t-adic counterexample transfers with exact scale to each irreducible P. -/
theorem robertson_counterexample (hp : Irreducible P) (B : ℕ) :
    let h := Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hp)
    exponentBound P (digitsAtInfinity P h S).hsum (B * P.natDegree) ↔
      exponentBound Polynomial.X (digitsAtInfinity Polynomial.X (by simp) S).hsum B := by
  intro h
  rw [robertson_formal, robertson_formal, Nat.mul_div_cancel _ h, Polynomial.natDegree_X,
    Nat.div_one]

end Plw

end
