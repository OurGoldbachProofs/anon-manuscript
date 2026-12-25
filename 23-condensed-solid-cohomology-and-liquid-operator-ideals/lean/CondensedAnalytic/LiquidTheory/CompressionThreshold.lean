import CondensedAnalytic.LiquidTheory.MixedCompression

/-! Arbitrarily large well-conditioned corners exclude the critical
line even if the realizing expansion is allowed to mix all coordinates. -/
noncomputable section
open Module Finset Filter
open scoped ENNReal Topology
namespace CondensedAnalytic.LiquidTheory.Mixed
variable {p q : ℝ≥0∞} {n m : ℕ}
open Approx Spectrum
variable [Fact (1 ≤ p)] [Fact (1 ≤ q)] {T : LSeq p →L[ℝ] LSeq q}
  {a r σ K : ℝ}

def gap (p q : ℝ≥0∞) (a : ℝ) := a⁻¹ - rho p + rho q

def Corners (T : LSeq p →L[ℝ] LSeq q) (hq : 2 ≤ q) (σ K : ℝ) :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ e f : Fin n ↪ ℕ, ∀ z,
    K * (n:ℝ) ^ (-σ) * ‖z‖ ≤ ‖block T hq e f z‖

lemma cost_exponent {w M d : ℝ} (hw : 0 < w) (hK : 0 < K)
    (h : w * (K * w ^ (-σ)) ^ r ≤ (w ^ d) ^ r * M) :
    w ^ (1 - (σ + d) * r) ≤ M / K ^ r := by
  rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hw.le, ← Real.rpow_mul hw.le] at h
  rw [show 1 - (σ+d)*r = (1 + -σ*r)-d*r by ring, Real.rpow_sub hw,
    Real.rpow_add hw,Real.rpow_one,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

theorem exponent_lower (hp : p ≤ 2) (hq : 2 ≤ q) (hK : 0 < K) (hc : Corners T hq σ K)
    (hr : 0 < r) (hu : r ≤ 1) (h : Expansion T (fun w => Moment w r)) :
    gap p q r ≤ σ := by
  obtain ⟨φ,y,hs,hw⟩ := h
  by_contra! he
  have ht : 0 < 1 - (σ + (rho p - rho q)) * r := by
    have ht' : σ + (rho p - rho q) < 1/r := by rw [one_div]; unfold gap at he; linarith
    exact sub_pos.mpr ((lt_div_iff₀ hr).mp ht')
  have hv := (tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hv.eventually (eventually_gt_atTop
    ((∑' i, size φ y i ^ r) / K ^ r)))
  obtain ⟨n,hn,e,f,hb⟩ := hc (max N 1)
  have hn' : 0 < n := le_trans (le_max_right _ _) hn
  exact (hN n ((le_max_left _ _).trans hn)).not_ge
    (cost_exponent (by positivity : 0 < (n:ℝ)) hK
      (mixed_lower hs hr hu hw hp hq e f (by positivity : 0 ≤ K * (n:ℝ) ^ (-σ)) hb))

theorem strict_lower (hp : p ≤ 2) (hq : 2 ≤ q) (hK : 0 < K) (hc : Corners T hq σ K)
    (ha : a ≤ 1) (h : LiquidExpansion T a) : gap p q a < σ := by
  obtain ⟨φ,y,hs,r,hr,hl,hw⟩ := h
  have := exponent_lower hp hq hK hc hr (hl.le.trans ha) ⟨φ,y,hs,hw⟩
  unfold gap at *
  linarith [one_div_lt_one_div_of_lt hr hl,one_div a,one_div r]

end CondensedAnalytic.LiquidTheory.Mixed
