module
public import LehmerHedgehogAndHankelSystems.LhhDworkBudget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace LehmerHedgehogAndHankelSystems

open PowerSeries Finset

noncomputable section

variable (q : ℕ) [hq : Fact q.Prime]

/-- The formal q-th root normalized at the origin. -/
def binomialRoot (G : PowerSeries ℤ) : PowerSeries ℚ :=
  subst ((q : PowerSeries ℚ) * integralArgument ℚ G) (PowerSeries.binomialSeries ℚ (q : ℚ)⁻¹)

lemma binomial_power_identity (t : ℚ) (k : ℕ) :
    PowerSeries.binomialSeries ℚ t ^ k = PowerSeries.binomialSeries ℚ ((k : ℚ) * t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, binomialSeries_add]

lemma binomialRoot_power {G : PowerSeries ℤ} (hg : constantCoeff G = 0) :
    binomialRoot q G ^ q = 1 + (q : PowerSeries ℚ) * integralArgument ℚ G := by
  have hu : constantCoeff ((q : PowerSeries ℚ) * integralArgument ℚ G) = 0 := by
    rw [map_mul, integralArgument_zero hg, mul_zero]
  have hs := HasSubst.of_constantCoeff_zero' hu
  rw [binomialRoot, ← subst_pow hs, binomial_power_identity,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq.out.ne_zero), ← Nat.cast_one,
    binomialSeries_nat, pow_one, subst_add hs, subst_X hs]
  simp
  simpa only [pow_zero] using subst_pow hs (1 : PowerSeries ℚ) 0

def rootNumerator (k : ℕ) : ℤ := ∏ j ∈ range k, (1 - (q : ℤ) * j)

lemma rootNumerator_identity (k : ℕ) :
    (↑(rootNumerator q k) : ℚ) =
      (descPochhammer ℤ k).smeval (q : ℚ)⁻¹ * (q : ℚ) ^ k := by
  unfold rootNumerator
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, Int.cast_mul, ih, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast, Int.cast_natCast, Int.cast_one, descPochhammer_succ_right,
      Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast, pow_zero, pow_one, nsmul_eq_mul, mul_one, pow_succ]
    have hp' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.out.ne_zero
    field_simp

lemma rootNumerator_residue (k : ℕ) : (↑(rootNumerator q k) : ZMod q) = 1 := by
  simp [rootNumerator]

def clearedRootCoeff (G : PowerSeries ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ range (n+1), ↑(n.factorial / k.factorial) * rootNumerator q k * coeff n (G ^ k)

theorem clearedRootCoeff_eq {G : PowerSeries ℤ} (hg : constantCoeff G = 0) (n : ℕ) :
    (↑(clearedRootCoeff q G n) : ℚ) = n.factorial * coeff n (binomialRoot q G) := by
  have hu : constantCoeff ((q : PowerSeries ℚ) * integralArgument ℚ G) = 0 := by
    rw [map_mul, integralArgument_zero hg, mul_zero]
  rw [clearedRootCoeff, Int.cast_sum, binomialRoot, series_coeff_subst_finite _ hu, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, rootNumerator_identity,
    Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul, binomialSeries_coeff,
    smul_eq_mul, mul_one, mul_pow, ← Nat.cast_pow (α := PowerSeries ℚ), coeff_natCast_mul, Nat.cast_pow,
    integralArgument, ← map_pow, coeff_map, Int.coe_castRingHom,
    Nat.cast_div_charZero (Nat.factorial_dvd_factorial (mem_range_succ_iff.mp hk))]
  have hf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

theorem clearedRootCoeff_residue {G : PowerSeries ℤ} (hg : constantCoeff G = 0)
    {n : ℕ} (hn : q ∣ n) :
    (↑(clearedRootCoeff q G n) : ZMod q) = (↑(coeff 1 G) : ZMod q) ^ n := by
  rw [clearedRootCoeff, Int.cast_sum, sum_range_succ]
  have h (k : ℕ) (hk : k ∈ range n) :
      (↑((↑(n.factorial / k.factorial) : ℤ) * rootNumerator q k * coeff n (G ^ k)) : ZMod q)
        = 0 := by
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff _ _).mpr (last_factor_dvd hn (mem_range.mp hk)),
      zero_mul, zero_mul]
  rw [sum_eq_zero h, zero_add, Nat.div_self (Nat.factorial_pos n), Nat.cast_one,
    one_mul, first_power_coeff hg, Int.cast_mul, rootNumerator_residue, one_mul, Int.cast_pow]

theorem binomialRoot_residues {G : PowerSeries ℤ} (hg : constantCoeff G = 0) :
    exponentialResidues q (binomialRoot q G) 1 (coeff 1 G) := by
  intro n
  refine ⟨↑(clearedRootCoeff q G n), ?_, ?_, ?_⟩
  · rw [← clearedRootCoeff_eq q hg, Rat.cast_intCast, PadicInt.coe_intCast]
  · intro hn
    rw [map_intCast, hn, clearedRootCoeff_residue q hg (dvd_zero q), pow_zero, Int.cast_one]
  intro r hr hn
  rw [map_intCast, hn, clearedRootCoeff_residue q hg (dvd_pow_self q hr.ne'), ZMod.pow_card_pow]

#print axioms binomial_power_identity
#print axioms binomialRoot_power
#print axioms rootNumerator_identity
#print axioms rootNumerator_residue
#print axioms clearedRootCoeff_eq
#print axioms clearedRootCoeff_residue
#print axioms binomialRoot_residues

end
end LehmerHedgehogAndHankelSystems

