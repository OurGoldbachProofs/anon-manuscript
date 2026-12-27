module
public import LehmerHedgehogAndHankelSystems.LhhDworkCriterion
public import LehmerHedgehogAndHankelSystems.LhhDworkSeries

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace LehmerHedgehogAndHankelSystems

open PowerSeries

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime]

theorem factorial_valuation (n : ℕ) :
    padicValRat p n.factorial =
      ↑(∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i) := by
  rw [padicValRat.of_nat, multiplicity_factorial (Nat.lt_succ_self (Nat.log p n))]

lemma exp_quotient_valuation (n : ℕ) :
    padicValRat p ((p : ℚ) ^ n / (n+1).factorial) =
      n - (multiplicity p (n+1).factorial : ℤ) := by
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [padicValRat.div (pow_ne_zero n hp') (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
    padicValRat.pow, padicValRat.self hp.out.one_lt, mul_one, padicValRat.of_nat]

lemma exp_quotient_integral (n : ℕ) :
    ‖((↑((p : ℚ) ^ n / (n+1).factorial)) : ℚ_[p])‖ ≤ 1 := by
  rw [Padic.norm_le_one_iff_val_nonneg, Padic.valuation_ratCast, exp_quotient_valuation]
  exact sub_nonneg.mpr (Int.ofNat_le.mpr (Nat.le_of_lt_succ
    (multiplicity_factorial_lt_of_ne_zero p (Nat.succ_ne_zero n))))

lemma rescaled_exp_dwork :
    ∃ B : PowerSeries ℤ_[p], constantCoeff B = 0 ∧
      PowerSeries.map (algebraMap ℚ ℚ_[p]) (rescale (p : ℚ) (exp ℚ)) =
        1 + p * toPadicSeries p B := by
  let b : ℕ → ℤ_[p]
    | 0 => 0
    | n+1 => Padic.lift _ (exp_quotient_integral p n)
  refine ⟨PowerSeries.mk b, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff, coeff_mk]
  ext n
  rw [coeff_map, coeff_rescale, coeff_exp, map_add, coeff_one, coeff_natCast_mul,
    coeff_toPadicSeries, coeff_mk]
  cases n with
  | zero => simp [b]
  | succ n =>
    simp only [b, PadicInt.coe_lift, Nat.succ_ne_zero, ↓reduceIte, zero_add,
      eq_ratCast, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_div, Rat.cast_one, pow_succ]
    ring

/-- The whole Artin–Hasse series over the p-adic integers, before truncation. -/
theorem artinHasse_integral :
    ∃ T : PowerSeries ℤ_[p], PowerSeries.map (algebraMap ℚ ℚ_[p]) (artinHasse p) =
      toPadicSeries p T := by
  have h : constantCoeff (PowerSeries.map (algebraMap ℚ ℚ_[p]) (artinHasse p)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
      artinHasse_one, map_one]
  apply (dieudonne_dwork p _ h).mpr
  obtain ⟨B, hB, hE⟩ := rescaled_exp_dwork p
  refine ⟨B, hB, ?_⟩
  rw [← map_pow, artinHasse_functional, map_mul, map_expand, hE]

theorem artinHasse_nonnegative (n : ℕ) :
    0 ≤ padicValRat p (coeff n (artinHasse p)) := by
  obtain ⟨T, hT⟩ := artinHasse_integral p
  have hc := congrArg (coeff n) hT
  rw [coeff_map, coeff_toPadicSeries, eq_ratCast] at hc
  rw [← Padic.valuation_ratCast, hc]
  exact PadicInt.valuation_coe_nonneg

lemma binomial_factor_valuation (n : ℕ) :
    (p : ℚ)⁻¹ - n ≠ 0 ∧ padicValRat p ((p : ℚ)⁻¹ - n) = -1 := by
  have ha : padicValRat p (p : ℚ)⁻¹ = -1 := by
    rw [padicValRat.inv, padicValRat.self hp.out.one_lt]
  have hb : 0 ≤ padicValRat p n := by rw [padicValRat.of_nat]; omega
  have hn : (p : ℚ)⁻¹ - n ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at ha
    omega
  refine ⟨hn, ?_⟩
  by_cases hz : n = 0
  · simp [hz]
  rw [sub_eq_add_neg, padicValRat.add_eq_of_lt _ _ _ _, ha]
  · rwa [← sub_eq_add_neg]
  · exact inv_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  · exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hz)
  · rw [padicValRat.neg]
    omega

lemma binomial_numerator_valuation (k : ℕ) :
    (descPochhammer ℤ k).smeval (p : ℚ)⁻¹ ≠ 0 ∧
    padicValRat p ((descPochhammer ℤ k).smeval (p : ℚ)⁻¹) = -k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hv := binomial_factor_valuation p k
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, pow_zero, pow_one, nsmul_eq_mul, mul_one]
    refine ⟨mul_ne_zero ih.1 hv.1, ?_⟩
    rw [padicValRat.mul ih.1 hv.1, ih.2, hv.2, Nat.cast_succ]
    ring

theorem binomial_root_valuation (k : ℕ) :
    Ring.choose (p : ℚ)⁻¹ k ≠ 0 ∧
      padicValRat p (Ring.choose (p : ℚ)⁻¹ k) = -k - (multiplicity p k.factorial : ℤ) := by
  have hn := binomial_numerator_valuation p k
  have hf : (k.factorial : ℚ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [Ring.choose_eq_smul, smul_eq_mul]
  refine ⟨mul_ne_zero hf hn.1, ?_⟩
  rw [padicValRat.mul hf hn.1, padicValRat.inv, padicValRat.of_nat, hn.2]
  ring

theorem binomial_scaled_valuation (k c : ℕ) :
    padicValRat p (Ring.choose (p : ℚ)⁻¹ k * ((p : ℚ) ^ c) ^ k) =
      (c - 1 : ℤ) * k - (multiplicity p k.factorial : ℤ) := by
  have hn := binomial_root_valuation p k
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [padicValRat.mul hn.1 (pow_ne_zero k (pow_ne_zero c hp')), hn.2, padicValRat.pow,
    padicValRat.pow, padicValRat.self hp.out.one_lt]
  ring

/-- One factor of p leaves the factorial denominator. Two suffice termwise. -/
theorem binomial_scale_wall (k : ℕ) :
    padicValRat p (Ring.choose (p : ℚ)⁻¹ k * (p : ℚ) ^ k) =
        -(multiplicity p k.factorial : ℤ) ∧
      0 ≤ padicValRat p (Ring.choose (p : ℚ)⁻¹ k * ((p : ℚ) ^ 2) ^ k) := by
  constructor
  · simpa using binomial_scaled_valuation p k 1
  rw [binomial_scaled_valuation]
  norm_num
  exact multiplicity_factorial_le p k

#print axioms factorial_valuation
#print axioms exp_quotient_valuation
#print axioms exp_quotient_integral
#print axioms rescaled_exp_dwork
#print axioms artinHasse_integral
#print axioms artinHasse_nonnegative
#print axioms binomial_factor_valuation
#print axioms binomial_numerator_valuation
#print axioms binomial_root_valuation
#print axioms binomial_scaled_valuation
#print axioms binomial_scale_wall

end
end LehmerHedgehogAndHankelSystems

