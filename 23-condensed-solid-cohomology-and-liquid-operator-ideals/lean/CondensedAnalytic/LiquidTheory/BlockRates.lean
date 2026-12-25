import CondensedAnalytic.LiquidTheory.CompressionThreshold
import CondensedAnalytic.LiquidTheory.RowBlock

/-! A summable moment estimate for rectangular dyadic panels. -/
noncomputable section
open Module Finset Filter
open scoped ENNReal Topology
namespace CondensedAnalytic.LiquidTheory.Mixed
variable {p q : ℝ≥0∞} {n m : ℕ}
open Approx Spectrum
variable [Fact (1 ≤ p)] [Fact (1 ≤ q)] {T : LSeq p →L[ℝ] LSeq q}
  {a r σ K : ℝ}

def powerRate (p q : ℝ≥0∞) (σ r : ℝ) := 1 + (-rho p + rho q - σ) * r

lemma choose_rate (p q : ℝ≥0∞) (ha : 0 < a) (hs : gap p q a < σ) :
    ∃ r, 0 < r ∧ r < a ∧ powerRate p q σ r < 0 := by
  let D := σ + rho p - rho q
  have hD : a⁻¹ < D := by unfold gap at hs; unfold D; linarith
  have h₀ := (inv_pos.mpr ha).trans hD
  have h₁ : D⁻¹ < a := (inv_lt_comm₀ h₀ ha).mpr hD
  obtain ⟨r,h,hr⟩ := exists_between h₁
  have h₂ := (div_lt_iff₀ h₀).mp (by simpa only [one_div] using h : 1/D < r)
  refine ⟨r,(inv_pos.mpr h₀).trans h,hr,?_⟩
  unfold D at h₂
  unfold powerRate
  linarith

lemma rate_formula (p q : ℝ≥0∞) {N : ℝ} (hn : 0 < N) (hk : 0 ≤ K) (σ r : ℝ) :
    N * (N ^ (-rho p) * (N ^ rho q * (K * N ^ (-σ)))) ^ r =
      K ^ r * N ^ powerRate p q σ r := by
  have he : N ^ (-rho p) * (N ^ rho q * (K * N ^ (-σ))) =
      K * N ^ (-rho p + rho q - σ) := by
    rw [sub_eq_add_neg,Real.rpow_add hn,Real.rpow_add hn]
    ring
  rw [he,Real.mul_rpow hk (by positivity),← Real.rpow_mul hn.le,powerRate,Real.rpow_add hn,
    Real.rpow_one]
  ring

def budget (p q : ℝ≥0∞) (K σ r : ℝ) (c j : ℕ) :=
  (2:ℝ)^c * K ^ r * ((2:ℝ) ^ powerRate p q σ r)^j

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
lemma budget_sum (h : powerRate p q σ r < 0) (K : ℝ) (c : ℕ) :
    Summable (budget p q K σ r c) :=
  (summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) h)).mul_left _

lemma budget_bound (p q : ℝ≥0∞) (hk : 0 ≤ K) (hr : 0 < r) (σ : ℝ) (c j : ℕ) :
    ((2^(j+c) : ℕ) : ℝ) * ((((2^(j+c) : ℕ) : ℝ) ^ (-rho p)) *
      (((2^j : ℕ) : ℝ) ^ rho q * (K * ((2:ℝ)^j) ^ (-σ)))) ^ r ≤
    budget p q K σ r c j := by
  push_cast
  have h₁ : (0:ℝ) < 2^j := by positivity
  have h₂ : (2:ℝ)^j ≤ 2^(j+c) := pow_le_pow_right₀ (by norm_num) (by omega)
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos h₁ h₂ (neg_nonpos.mpr (rho_nonneg p)))
      (by positivity)) hr.le) (by positivity)).trans ?_
  rw [pow_add,mul_comm ((2:ℝ)^j),mul_assoc,rate_formula p q h₁ hk,
    ← Real.rpow_natCast_mul (by norm_num),mul_comm (j:ℝ),Real.rpow_mul_natCast (by norm_num),
    ← mul_assoc]
  exact le_rfl

end CondensedAnalytic.LiquidTheory.Mixed
