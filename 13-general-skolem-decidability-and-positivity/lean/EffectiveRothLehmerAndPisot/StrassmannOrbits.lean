module

public import EffectiveRothLehmerAndPisot.StrassmannNewton

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveRothLehmerAndPisot

noncomputable section
open Filter Topology


variable {A : Type*} [Ring A] {p : ℕ} [hp : Fact p.Prime]

def orbitPadic (p : ℕ) [Fact p.Prime] (Y : A) (L : A →+ ℤ) (n : ℕ) : ℚ_[p] :=
  (L (Y^n) : ℚ_[p])

lemma orbit_difference (Y : A) (L : A →+ ℤ) (k n : ℕ) :
    (fwdDiff 1)^[k] (orbitPadic p Y L) n = (L (Y^n * (Y-1)^k) : ℚ_[p]) := by
  induction k generalizing n with
  | zero => simp [orbitPadic]
  | succ k ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih, ih, ← Int.cast_sub, ← map_sub,
      ← sub_mul, pow_succ, show Y^n * Y - Y^n = Y^n * (Y-1) by rw [mul_sub, mul_one],
      mul_assoc, ← pow_succ']

lemma orbit_coeff {Y Z : A} (hY : Y = 1 + (p^2 : ℕ) • Z) (L : A →+ ℤ) (k : ℕ) :
    dividedDifference (orbitPadic p Y L) k =
      (p : ℚ_[p])^(2*k) * (L (Z^k) : ℚ_[p]) / k.factorial := by
  rw [dividedDifference, orbit_difference, pow_zero, one_mul, hY, add_sub_cancel_left,
    nsmul_eq_mul, (Nat.cast_commute (p^2) Z).mul_pow, ← Nat.cast_pow, ← nsmul_eq_mul,
    map_nsmul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ← pow_mul, Nat.cast_pow]

lemma padic_factorial_lower (k : ℕ) :
    ‖(p : ℚ_[p])‖^k ≤ ‖(k.factorial : ℚ_[p])‖ := by
  have hk : (k.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hb := pow_le_pow_of_le_one (norm_nonneg _) (Padic.norm_p_lt_one (p := p)).le
    (multiplicity_factorial_le p k)
  refine hb.trans_eq ?_
  rw [Padic.norm_eq_zpow_neg_valuation hk, Padic.valuation_natCast, zpow_neg, zpow_natCast,
    Padic.norm_p, inv_pow]

lemma orbit_coeff_norm {Y Z : A} (hY : Y = 1 + (p^2 : ℕ) • Z) (L : A →+ ℤ) (k : ℕ) :
    ‖dividedDifference (orbitPadic p Y L) k‖ ≤ ‖(p : ℚ_[p])‖^k := by
  rw [orbit_coeff hY, norm_div, norm_mul, norm_pow, div_le_iff₀
    (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr k.factorial_ne_zero))]
  have ht := IsUltrametricDist.norm_intCast_le_one ℚ_[p] (L (Z^k))
  refine (mul_le_of_le_one_right (by positivity) ht).trans ?_
  rw [two_mul, pow_add]
  exact mul_le_mul_of_nonneg_left (padic_factorial_lower _) (by positivity)

lemma orbit_coeff_tends {Y Z : A} (hY : Y = 1 + (p^2 : ℕ) • Z) (L : A →+ ℤ) :
    Tendsto (dividedDifference (orbitPadic p Y L)) atTop (𝓝 0) :=
  squeeze_zero_norm (orbit_coeff_norm hY L)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one)

/-- An arbitrary additive observation of an integral matrix orbit is allowed.
A single nonzero sampled term controls the zero count through its valuation. -/
theorem strassmann_orbit_index {Y Z : A} (hY : Y = 1 + (p^2 : ℕ) • Z) (L : A →+ ℤ)
    {m : ℕ} (hm : L (Y^m) ≠ 0) :
    ∃ d ≤ padicValInt p (L (Y^m)), StrassmannIndex
      (newtonPower (dividedDifference (orbitPadic p Y L))) d := by
  let N := padicValInt p (L (Y^m))
  have h : ‖orbitPadic p Y L m‖ = ‖(p : ℚ_[p])‖^N := by
    rw [orbitPadic, Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr hm),
      Padic.valuation_intCast, zpow_neg, zpow_natCast, Padic.norm_p, inv_pow]
  refine newton_root_bound (orbit_coeff_tends hY L) (m := m)
    (C := ‖(p : ℚ_[p])‖^(N+1)) (by positivity) ?_ ?_
  · rw [h, pow_succ]
    have hpos : 0 < ‖(p : ℚ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    exact mul_lt_of_lt_one_right (by positivity) Padic.norm_p_lt_one
  · exact fun k hk ↦ (orbit_coeff_norm hY L k).trans
      (pow_le_pow_of_le_one (norm_nonneg _) Padic.norm_p_lt_one.le hk)

/-- The index ceiling is used only for the scan. Its proof is independent
of the interpolation and of the bound on the number of zeros. -/
theorem strassmann_orbit_scan {Y Z : A} (hY : Y = 1 + (p^2 : ℕ) • Z) (L : A →+ ℤ)
    {m : ℕ} (hm : L (Y^m) ≠ 0) (B : ℕ) (hB : ∀ n : ℕ, L (Y^n) = 0 → n ≤ B) :
    (∀ n, n ∈ strassmannScan (fun j ↦ L (Y^j) = 0) B ↔ L (Y^n) = 0) ∧
    (strassmannScan (fun j ↦ L (Y^j) = 0) B).card ≤ min (padicValInt p (L (Y^m))) (B+1) := by
  obtain ⟨d, hd, hi⟩ := strassmann_orbit_index hY L hm
  have ht := orbit_coeff_tends hY L
  obtain ⟨he, hc⟩ := strassmann_scan_correct (newtonPower_tends ht) hi
    (fun j ↦ L (Y^j) = 0) (fun j ↦ by rw [newton_interpolation ht, orbitPadic,
      Int.cast_eq_zero]) B hB
  exact ⟨he, hc.trans (min_le_min hd le_rfl)⟩

#print axioms orbit_difference
#print axioms orbit_coeff
#print axioms padic_factorial_lower
#print axioms orbit_coeff_norm
#print axioms orbit_coeff_tends
#print axioms strassmann_orbit_index
#print axioms strassmann_orbit_scan

end
end EffectiveRothLehmerAndPisot
