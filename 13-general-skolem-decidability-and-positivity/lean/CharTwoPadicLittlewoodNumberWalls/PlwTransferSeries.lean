module

public import CharTwoPadicLittlewoodNumberWalls.PlwTransferExponent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace Plw

variable {K : Type*} [Field K]
variable (P : Polynomial K) (hP : 0 < P.natDegree) (S : ℕ → K)

/-- Multiplication by P shifts the prescribed coefficients. -/
theorem shifted_residue (Q : Polynomial K) :
    substituted P hP S (P * Q) = substituted P hP (fun n => S (n+1)) Q := by
  have he : (substituted P hP S).comp (LinearMap.mulLeft K P) =
      substituted P hP (fun n => S (n+1)) := by
    apply ((blockSequence P hP).basis (blockSequence_unit P hP)).ext
    intro n
    rw [Polynomial.Sequence.basis_eq_self, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    change substituted P hP S (P * (Polynomial.X ^ (n % P.natDegree) * P ^ (n / P.natDegree))) =
      substituted P hP _ (Polynomial.X ^ (n % P.natDegree) * P ^ (n / P.natDegree))
    rw [mul_left_comm, ← pow_succ', substituted_block P hP S (Nat.mod_lt _ hP),
      substituted_block P hP _ (Nat.mod_lt _ hP)]
  exact DFunLike.congr_fun he Q

/-- Coefficients before depth e vanish. The coefficient at depth e is S₀/lc(P). -/
theorem first_block {z : ℤ} (hz : z ≤ (P.natDegree : ℤ)) :
    (fractionalSeries (substituted P hP S)).coeff z =
      if z = (P.natDegree : ℤ) then S 0 / P.leadingCoeff else 0 := by
  by_cases h : 0 < z
  · let j := z.toNat - 1
    have hj : j < P.natDegree := by unfold j; omega
    have he : z = (j : ℤ) + 1 := by unfold j; omega
    rw [he, fractional_coeff]
    have hv := substituted_block P hP S hj 0
    rw [pow_zero, mul_one] at hv
    rw [hv]
    norm_cast
  rw [fractional_nonpos _ (by omega), ite_eq_right (by omega)]

theorem no_positive_powers {z : ℤ} (hz : z ≤ 0) :
    (atInfinity P * fractionalSeries (substituted P hP S)).coeff z =
      if z = 0 then S 0 else 0 := by
  conv_lhs => lhs; lhs; rw [P.as_sum_range_C_mul_X_pow]
  rw [map_sum, Finset.sum_mul, HahnSeries.coeff_sum,
    Finset.sum_eq_single_of_mem P.natDegree (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · rw [infinity_monomial, HahnSeries.coeff_single_mul, first_block P hP S (by omega)]
    by_cases he : z = 0
    · rw [ite_eq_left (by omega), ite_eq_left he, Polynomial.coeff_natDegree, mul_div_cancel₀ _
        (Polynomial.leadingCoeff_ne_zero.mpr (positiveDegree_ne_zero hP))]
    · rw [ite_eq_right (by omega), ite_eq_right he, mul_zero]
  intro b hb hne
  have := Finset.mem_range.mp hb
  rw [infinity_monomial, HahnSeries.coeff_single_mul, first_block P hP S (by omega),
    ite_eq_right (by omega), mul_zero]

/-- The actual Laurent series satisfies the radix-P expansion law. -/
theorem substitution_law :
    atInfinity P * fractionalSeries (substituted P hP S) =
      HahnSeries.C (S 0) + fractionalSeries (substituted P hP (fun n => S (n+1))) := by
  apply HahnSeries.ext
  funext z
  rw [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hz : z ≤ 0
  · rw [no_positive_powers P hP S hz, fractional_nonpos _ hz, add_zero]
    by_cases h0 : z = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0]
  let n := z.toNat - 1
  have he : z = (n : ℤ) + 1 := by unfold n; omega
  rw [he, fractional_multiply, shifted_residue, fractional_coeff, ite_eq_right (by omega), zero_add]

/-- Substitution of t itself recovers the original series. -/
theorem substitution_X (n : ℕ) :
    (fractionalSeries (substituted Polynomial.X (by simp) S)).coeff (n+1 : ℤ) = S n := by
  rw [fractional_coeff]
  simpa using substituted_block Polynomial.X (by simp) S (j := 0) (by simp) n

end Plw

end
