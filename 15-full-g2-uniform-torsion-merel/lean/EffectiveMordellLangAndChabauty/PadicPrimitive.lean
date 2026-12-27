module

public import EffectiveMordellLangAndChabauty.PadicDisk

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty
noncomputable section

open Filter Topology

open IsUltrametricDist

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem diskNeighborhood {z : K} (hz : ‖z‖ ≤ 1) : ∀ᶠ x in 𝓝 z, ‖x‖ ≤ 1 := by
  have h : Metric.closedBall (0 : K) 1 ∈ 𝓝 z :=
    (isOpen_closedBall 0 one_ne_zero).mem_nhds (by simpa using hz)
  filter_upwards [h] with x hx
  simpa using hx

variable [CompleteSpace K]

/-- Division at z also proves continuity up to the boundary. -/
theorem diskContinuous {a : ℕ → K} (ha : Tendsto a atTop (𝓝 0))
    {z : K} (hz : ‖z‖ ≤ 1) :
    Tendsto (fun x ↦ ∑' n : ℕ, a n * x ^ n) (𝓝 z) (𝓝 (∑' n : ℕ, a n * z ^ n)) := by
  obtain ⟨B, hB⟩ := (residual_null ha hz).norm.bddAbove_range
  have hlim : Tendsto (fun x ↦ ‖x - z‖ * B) (𝓝 z) (𝓝 0) := by
    simpa using (((tendsto_id (x := 𝓝 z)).sub_const z).norm.mul_const B)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [diskNeighborhood hz] with x hx
  change ‖(∑' n : ℕ, a n * x ^ n) - residual a z 0‖ ≤ _
  rw [residual_eval ha hz hx, add_sub_cancel_left, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply norm_tsum_le_of_forall_le
  intro n
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans
    (hB (Set.mem_range_self (n + 1)))

/-- The difference quotient is another restricted series. -/
theorem derivativeResidual {a : ℕ → K} (ha : Tendsto a atTop (𝓝 0))
    {z : K} (hz : ‖z‖ ≤ 1) :
    HasDerivAt (fun x ↦ ∑' n : ℕ, a n * x ^ n)
      (∑' n : ℕ, residual a z (n + 1) * z ^ n) z := by
  have hb : Tendsto (fun n : ℕ ↦ residual a z (n + 1)) atTop (𝓝 0) :=
    (residual_null ha hz).comp (tendsto_add_atTop_nat 1)
  rw [hasDerivAt_iff_tendsto_slope]
  apply ((diskContinuous hb hz).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [(diskNeighborhood hz).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with x hx hne
  rw [slope_def_field]
  change _ = ((∑' n : ℕ, a n * x ^ n) - residual a z 0) / (x - z)
  rw [residual_eval ha hz hx, add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]

/-- Differentiating a restricted series in the closed unit disk.
For bₙ the coefficients after one division, the auxiliary terms
n bₙ zⁿ telescope, with no loss of convergence. -/
theorem derivativeDisk {a : ℕ → K} (ha : Tendsto a atTop (𝓝 0)) {z : K} (hz : ‖z‖ ≤ 1) :
    HasDerivAt (fun x ↦ ∑' n : ℕ, a n * x ^ n)
      (∑' n : ℕ, a (n + 1) * (↑n + 1) * z ^ n) z := by
  let b : ℕ → K := fun n ↦ residual a z (n + 1)
  let u : ℕ → K := fun n ↦ b n * z ^ n
  let v : ℕ → K := fun n ↦ n * u n
  have hb : Tendsto b atTop (𝓝 0) := (residual_null ha hz).comp (tendsto_add_atTop_nat 1)
  have hu : Summable u := diskSummable hb hz 0
  have hv : Summable v := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
      NormedAddGroup.tendsto_nhds_zero]
    intro ε hε
    filter_upwards [NormedAddGroup.tendsto_nhds_zero.mp hu.tendsto_cofinite_zero ε hε] with n hn
    rw [show v n = n * u n from rfl, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one K n)).trans_lt hn
  have hshift : ∑' n, v (n + 1) = ∑' n, v n := by
    simpa [show v 0 = 0 by simp [v]] using hv.tsum_eq_zero_add.symm
  have heq : (∑' n : ℕ, a (n + 1) * (↑n + 1) * z ^ n) = ∑' n, u n := by
    calc
      _ = ∑' n : ℕ, ((u n + v n) - v (n + 1)) := by
        apply tsum_congr
        intro n
        rw [residual_step ha hz (n + 1)]
        simp only [v, u, b, Nat.cast_add, Nat.cast_one, pow_succ]
        ring
      _ = _ := by
        rw [(hu.add hv).tsum_sub ((summable_nat_add_iff 1).mpr hv), hu.tsum_add hv,
          hshift, add_sub_cancel_right]
  rw [heq]
  exact derivativeResidual ha hz

variable {p : ℕ} [Fact p.Prime]

/-- Pulling the form back under t = p x accounts for the extra factor p. -/
theorem integralFormalDerivative (a : PowerSeries ℤ_[p]) (c : ℚ_[p]) :
    PowerSeries.derivative (PowerSeries.mk (diskCoeff a c)) =
    PowerSeries.mk (fun n ↦ ((PowerSeries.coeff n a : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ (n + 1)) := by
  apply PowerSeries.ext
  intro n
  have hn : ((n + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    diskCoeff, ← Nat.cast_succ, div_mul_cancel₀ _ hn]

theorem integralDerivative (a : PowerSeries ℤ_[p]) (c : ℚ_[p]) {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) :
    HasDerivAt (diskIntegral a c)
      (p * ∑' n : ℕ, ((PowerSeries.coeff n a : ℤ_[p]) : ℚ_[p]) * (p * x) ^ n) x := by
  have heq : (∑' n : ℕ, diskCoeff a c (n + 1) * (↑n + 1) * x ^ n) =
      p * ∑' n : ℕ, ((PowerSeries.coeff n a : ℤ_[p]) : ℚ_[p]) * (p * x) ^ n := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    have h := congrArg (PowerSeries.coeff n) (integralFormalDerivative a c)
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at h
    rw [h, pow_succ, mul_pow]
    ring
  rw [← heq]
  exact derivativeDisk (diskCoeff_null a c) hx

#print axioms diskNeighborhood
#print axioms diskContinuous
#print axioms derivativeResidual
#print axioms derivativeDisk
#print axioms integralFormalDerivative
#print axioms integralDerivative

end
end EffectiveMordellLangAndChabauty
