module

public import EffectiveMordellLangAndChabauty.PadicStrassmann

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty
noncomputable section

open Filter Topology

/-- Stoll's exact local correction over an unramified ground field.
The finite search includes every admissible index, also at two. -/
def diskDelta (p m : ℕ) : ℕ :=
  (Finset.range (m + 2)).sup fun d ↦
    if padicValNat p (m + 1) + d ≤ padicValNat p (m + d + 1) then d else 0

variable {p m : ℕ} [hp : Fact p.Prime]

theorem denominator_log (p : ℕ) [hp' : Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    padicValNat p n ≤ Nat.log p n := by
  rw [Nat.padicValNat_def]
  exact Nat.le_log_of_pow_le hp'.out.one_lt (Nat.le_of_dvd hn (pow_multiplicity_dvd p n))

theorem denominator_double (p : ℕ) [hp' : Fact p.Prime] (n : ℕ) :
    2 * padicValNat p n ≤ n := by
  rw [Nat.padicValNat_def]
  exact (Nat.mul_le_mul_right _ hp'.out.two_le).trans mul_multiplicity_le

theorem le_diskDelta {d : ℕ}
    (hd : padicValNat p (m + 1) + d ≤ padicValNat p (m + d + 1)) :
    d ≤ diskDelta p m := by
  have hmem : d ∈ Finset.range (m + 2) := by
    have := denominator_double p (m + d + 1)
    rw [Finset.mem_range]
    omega
  unfold diskDelta
  exact Finset.le_sup_of_le hmem (by rw [ite_eq_left hd])

omit hp in
theorem diskDelta_spec (p m : ℕ) :
    padicValNat p (m + 1) + diskDelta p m ≤ padicValNat p (m + diskDelta p m + 1) := by
  obtain ⟨d, _, hd⟩ := Finset.exists_mem_eq_sup (Finset.range (m + 2))
    (by simp) (fun d ↦ if padicValNat p (m + 1) + d ≤ padicValNat p (m + d + 1)
      then d else 0)
  unfold diskDelta
  rw [hd]
  split <;> simp_all

omit hp in
theorem diskDelta_mul_le : (p - 2) * diskDelta p m ≤ m := by
  have hd := diskDelta_spec p m
  have hmul : p * diskDelta p m ≤ m + diskDelta p m + 1 := by
    apply (Nat.mul_le_mul_left p ((Nat.le_add_left _ _).trans hd)).trans
    rw [Nat.padicValNat_def]
    exact mul_multiplicity_le
  rw [Nat.sub_mul]
  by_cases h : diskDelta p m = 0
  · simp [h]
  omega

omit hp in
theorem diskDelta_zero (h : m + 2 < p) : diskDelta p m = 0 := by
  by_contra hn
  have := (Nat.mul_le_mul_left (p - 2) (Nat.one_le_iff_ne_zero.mpr hn)).trans
    diskDelta_mul_le
  omega

/-- Order in the reduction of a nonzero integral differential. -/
def DiskOrder (a : PowerSeries ℤ_[p]) (m : ℕ) : Prop :=
  (∀ i < m, ‖PowerSeries.coeff i a‖ < 1) ∧ ‖PowerSeries.coeff m a‖ = 1

/-- After the change of variable t = p x the constant can be arbitrary. -/
def diskCoeff (a : PowerSeries ℤ_[p]) (c : ℚ_[p]) : ℕ → ℚ_[p]
  | 0 => c
  | n + 1 => ((PowerSeries.coeff n a : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ (n + 1) / ↑(n + 1 : ℕ)

def diskIntegral (a : PowerSeries ℤ_[p]) (c x : ℚ_[p]) : ℚ_[p] :=
  ∑' n : ℕ, diskCoeff a c n * x ^ n

/-- The power of the prime is exact before inserting the unit bound. -/
theorem diskCoeff_norm (a : PowerSeries ℤ_[p]) (c : ℚ_[p]) (n : ℕ) :
    ‖diskCoeff a c (n + 1)‖ = ‖PowerSeries.coeff n a‖ *
      (p : ℝ) ^ ((padicValNat p (n + 1) : ℤ) - ↑(n + 1 : ℕ)) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hn : ((n + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [diskCoeff, norm_div, norm_mul, PadicInt.norm_coe, Padic.norm_p_pow,
    Padic.norm_eq_zpow_neg_valuation hn, Padic.valuation_natCast, Nat.padicValNat_def,
    mul_div_assoc, ← zpow_sub₀ hp0]
  congr 2
  omega

theorem diskCoeff_le (a : PowerSeries ℤ_[p]) (c : ℚ_[p]) (n : ℕ) :
    ‖diskCoeff a c (n + 1)‖ ≤
      (p : ℝ) ^ ((padicValNat p (n + 1) : ℤ) - ↑(n + 1 : ℕ)) := by
  rw [diskCoeff_norm]
  exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)

theorem diskCoeff_null (a : PowerSeries ℤ_[p]) (c : ℚ_[p]) :
    Tendsto (diskCoeff a c) atTop (𝓝 0) := by
  have hp1 : 1 < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  rw [← tendsto_add_atTop_iff_nat 1, NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨B, hB⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
  filter_upwards [eventually_ge_atTop (2 * B)] with n hn
  refine (diskCoeff_le a c n).trans_lt (lt_of_le_of_lt ?_ hB)
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]
  have h := denominator_double p (n + 1)
  exact zpow_le_zpow_right₀ hp1.le (by omega)

theorem diskIntegral_hasSum (a : PowerSeries ℤ_[p]) (c : ℚ_[p]) {x : ℚ_[p]}
    (hx : ‖x‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ diskCoeff a c n * x ^ n) (diskIntegral a c x) :=
  (diskSummable (diskCoeff_null a c) hx 0).hasSum

theorem diskIntegral_series (a : PowerSeries ℤ_[p]) (c : ℚ_[p]) {x : ℚ_[p]}
    (hx : ‖x‖ ≤ 1) :
    diskIntegral a c x = c + ∑' n : ℕ,
      ((PowerSeries.coeff n a : ℤ_[p]) : ℚ_[p]) * (p * x) ^ (n + 1) / ↑(n + 1 : ℕ) := by
  rw [diskIntegral, (diskIntegral_hasSum a c hx).summable.tsum_eq_zero_add,
    diskCoeff, pow_zero, mul_one]
  congr 1
  apply tsum_congr
  intro n
  rw [diskCoeff, mul_pow, div_mul_eq_mul_div, mul_assoc]

theorem diskTail {a : PowerSeries ℤ_[p]} (ha : DiskOrder a m) (c : ℚ_[p])
    (i : ℕ) (hi : 1 + m + diskDelta p m < i) :
    ‖diskCoeff a c i‖ < ‖diskCoeff a c (m + 1)‖ := by
  obtain _ | i := i
  · omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
  have h : padicValNat p (m + d + 1) < padicValNat p (m + 1) + d :=
    lt_of_not_ge fun h ↦ (show diskDelta p m < d by omega).not_ge (le_diskDelta h)
  refine (diskCoeff_le a c (m + d)).trans_lt ?_
  rw [diskCoeff_norm, ha.2, one_mul]
  exact zpow_lt_zpow_right₀ (Nat.one_lt_cast.mpr hp.out.one_lt) (by omega)

/-- Stoll's local bound on each residue disk with x = t/p. -/
theorem diskBound {a : PowerSeries ℤ_[p]} {c : ℚ_[p]} (ha : DiskOrder a m)
    (S : Finset ℚ_[p]) (hs : ∀ x ∈ S, ‖x‖ ≤ 1 ∧ diskIntegral a c x = 0) :
    S.card ≤ 1 + m + diskDelta p m := by
  apply strassmannDisk (diskCoeff_null a c) _ ⟨m + 1, le_rfl⟩ (diskTail ha c) S hs
  rw [diskCoeff_norm, ha.2, one_mul]
  exact zpow_pos (Nat.cast_pos.mpr hp.out.pos) _

#print axioms denominator_log
#print axioms denominator_double
#print axioms le_diskDelta
#print axioms diskDelta_spec
#print axioms diskDelta_mul_le
#print axioms diskDelta_zero
#print axioms diskCoeff_norm
#print axioms diskCoeff_le
#print axioms diskCoeff_null
#print axioms diskIntegral_hasSum
#print axioms diskIntegral_series
#print axioms diskTail
#print axioms diskBound

end
end EffectiveMordellLangAndChabauty
