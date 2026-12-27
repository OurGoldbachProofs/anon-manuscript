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

/-- Finite expression for the n-th coefficient of exp(U) multiplied by n!. -/
def clearedExpCoeff {R : Type*} [CommRing R] (U : PowerSeries R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), (↑(n.factorial / k.factorial) : R) * coeff n (U ^ k)

lemma clearedExpCoeff_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (U : PowerSeries R) (n : ℕ) :
    f (clearedExpCoeff U n) = clearedExpCoeff (PowerSeries.map f U) n := by
  unfold clearedExpCoeff
  simp only [map_sum, map_mul, map_natCast, ← map_pow, coeff_map]

lemma series_coeff_subst_finite {R : Type*} [CommRing R] (F : PowerSeries R)
    {U : PowerSeries R} (hu : constantCoeff U = 0) (n : ℕ) :
    coeff n (subst U F) = ∑ k ∈ Finset.range (n + 1), coeff k F * coeff n (U ^ k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hu)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  rw [Function.mem_support] at hk
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra! h
  have hd : X ^ k ∣ U ^ k := pow_dvd_pow_of_dvd (X_dvd_iff.mpr hu) k
  exact hk (by rw [X_pow_dvd_iff.mp hd n h, mul_zero])

lemma clearedExpCoeff_eq {U : PowerSeries ℚ} (hu : constantCoeff U = 0) (n : ℕ) :
    clearedExpCoeff U n = n.factorial * coeff n (formalExponential U) := by
  rw [formalExponential, series_coeff_subst_finite _ hu, Finset.mul_sum, clearedExpCoeff]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.cast_div_charZero (Nat.factorial_dvd_factorial (Finset.mem_range_succ_iff.mp hk)),
    coeff_exp, Algebra.algebraMap_self_apply]
  ring

lemma first_power_coeff {R : Type*} [CommRing R]
    {U : PowerSeries R} (hu : constantCoeff U = 0) (n : ℕ) :
    coeff n (U ^ n) = coeff 1 U ^ n := by
  obtain ⟨V, hv⟩ := X_dvd_iff.mpr hu
  have h (G : PowerSeries R) (m : ℕ) : coeff m (X ^ m * G) = constantCoeff G := by
    simpa only [zero_add, coeff_zero_eq_constantCoeff] using coeff_X_pow_mul G m 0
  have h1 : coeff 1 U = constantCoeff V := by rw [hv, ← pow_one X, h]
  rw [h1, hv, mul_pow, h, map_pow]

lemma last_factor_dvd {n k q : ℕ} (h : q ∣ n) (hk : k < n) :
    q ∣ n.factorial / k.factorial := by
  rw [Nat.dvd_div_iff_mul_dvd (Nat.factorial_dvd_factorial hk.le), mul_comm]
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.factorial_succ]
    exact Nat.mul_dvd_mul h (Nat.factorial_dvd_factorial (Nat.le_of_lt_succ hk))

variable (q : ℕ) [hq : Fact q.Prime]

/-- At degrees divisible by q only the last term of the cleared exponential
contributes modulo q. -/
theorem clearedExpCoeff_residue {T : PowerSeries ℤ_[q]} (ht : constantCoeff T = 0)
    {n : ℕ} (hn : q ∣ n) :
    PadicInt.toZMod (clearedExpCoeff T n) = PadicInt.toZMod (coeff 1 T) ^ n := by
  rw [clearedExpCoeff, map_sum, Finset.sum_range_succ]
  have h (k : ℕ) (hk : k ∈ Finset.range n) :
      PadicInt.toZMod ((↑(n.factorial / k.factorial) : ℤ_[q]) * coeff n (T ^ k)) = 0 := by
    rw [map_mul, map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr
      (last_factor_dvd hn (Finset.mem_range.mp hk)), zero_mul]
  rw [Finset.sum_eq_zero h, zero_add, Nat.div_self (Nat.factorial_pos n), Nat.cast_one,
    one_mul, first_power_coeff ht, map_pow]

lemma padicValRat_of_unit_residue {a : ℚ} {b : ℤ_[q]}
    (he : (a : ℚ_[q]) = ↑b) (h : PadicInt.toZMod b ≠ 0) :
    a ≠ 0 ∧ padicValRat q a = 0 := by
  have hb : b ≠ 0 := by
    intro h0
    exact h (by rw [h0, map_zero])
  have hv : b.valuation = 0 := by
    by_contra hn
    have hd := (PadicInt.mem_span_pow_iff_le_valuation b hb 1).mpr (Nat.pos_of_ne_zero hn)
    rw [pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker] at hd
    exact h hd
  constructor
  · intro h0
    rw [h0, Rat.cast_zero] at he
    exact hb (PadicInt.coe_inj.mp he.symm)
  rw [← Padic.valuation_ratCast, he, PadicInt.valuation_coe, hv, Nat.cast_zero]

/-- Sharp denominator valuation for exp(U) at multiples of q, assuming that
U lies in X ℤ_q[[X]] and its linear coefficient is a unit. -/
theorem exponential_other_place {U : PowerSeries ℚ} (hu : constantCoeff U = 0)
    {T : PowerSeries ℤ_[q]} (ht : constantCoeff T = 0)
    (he : PowerSeries.map (algebraMap ℚ ℚ_[q]) U = toPadicSeries q T)
    (hu1 : PadicInt.toZMod (coeff 1 T) ≠ 0) {n : ℕ} (hn : q ∣ n) :
    coeff n (formalExponential U) ≠ 0 ∧
      padicValRat q (coeff n (formalExponential U)) = -(multiplicity q n.factorial : ℤ) := by
  have hc : (↑(clearedExpCoeff U n) : ℚ_[q]) = ↑(clearedExpCoeff T n) := by
    change algebraMap ℚ ℚ_[q] _ = algebraMap ℤ_[q] ℚ_[q] _
    rw [clearedExpCoeff_map, he, clearedExpCoeff_map]
    rfl
  have hr := padicValRat_of_unit_residue q hc
    (by rw [clearedExpCoeff_residue q ht hn]; exact pow_ne_zero n hu1)
  rw [clearedExpCoeff_eq hu] at hr
  have ha := right_ne_zero_of_mul hr.1
  refine ⟨ha, ?_⟩
  have hv := hr.2
  rw [padicValRat.mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) ha, padicValRat.of_nat] at hv
  omega

variable {p : ℕ} [hp : Fact p.Prime]

lemma artinHasseLog_q_integral (h : q ≠ p) (n : ℕ) :
    ‖(↑(coeff n (artinHasseLog p)) : ℚ_[q])‖ ≤ 1 := by
  rw [Padic.norm_le_one_iff_val_nonneg, Padic.valuation_ratCast, artinHasseLog, coeff_mk]
  split
  · next he =>
      obtain ⟨j, rfl⟩ := he
      have hd : ¬ q ∣ p ^ j := by
        intro hd
        exact h ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp (hq.out.dvd_of_dvd_pow hd))
      rw [padicValRat.inv, padicValRat.of_nat,
        Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr hd))]
      simp
  · simp

lemma artinHasseLog_q_lift (h : q ≠ p) :
    ∃ T : PowerSeries ℤ_[q], constantCoeff T = 0 ∧ coeff 1 T = 1 ∧
      PowerSeries.map (algebraMap ℚ ℚ_[q]) (artinHasseLog p) = toPadicSeries q T := by
  let T : PowerSeries ℤ_[q] :=
    PowerSeries.mk fun n => Padic.lift _ (artinHasseLog_q_integral q h n)
  have he (n : ℕ) : (↑(coeff n T) : ℚ_[q]) = ↑(coeff n (artinHasseLog p)) := by
    unfold T
    rw [coeff_mk, PadicInt.coe_lift]
  refine ⟨T, ?_, ?_, ?_⟩
  · apply PadicInt.coe_inj.mp
    rw [← coeff_zero_eq_constantCoeff, he, coeff_zero_eq_constantCoeff,
      artinHasseLog_zero, Rat.cast_zero, PadicInt.coe_zero]
  · apply PadicInt.coe_inj.mp
    rw [he, artinHasseLog, coeff_mk]
    simp
  ext n
  rw [coeff_map, eq_ratCast, coeff_toPadicSeries, he]

/-- Every other prime occurs with the full factorial loss along its multiples. -/
theorem artinHasse_other_place (h : q ≠ p) {n : ℕ} (hn : q ∣ n) :
    coeff n (artinHasse p) ≠ 0 ∧
      padicValRat q (coeff n (artinHasse p)) = -(multiplicity q n.factorial : ℤ) := by
  obtain ⟨T, ht, h1, he⟩ := artinHasseLog_q_lift q h
  exact exponential_other_place q (artinHasseLog_zero p) ht he (by rw [h1, map_one]; exact one_ne_zero) hn

#print axioms clearedExpCoeff_map
#print axioms series_coeff_subst_finite
#print axioms clearedExpCoeff_eq
#print axioms first_power_coeff
#print axioms last_factor_dvd
#print axioms clearedExpCoeff_residue
#print axioms padicValRat_of_unit_residue
#print axioms exponential_other_place
#print axioms artinHasseLog_q_integral
#print axioms artinHasseLog_q_lift
#print axioms artinHasse_other_place

end
end LehmerHedgehogAndHankelSystems

