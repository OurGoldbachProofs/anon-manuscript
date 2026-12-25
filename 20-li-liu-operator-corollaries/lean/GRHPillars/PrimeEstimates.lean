module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

public import GRHPillars.SharpPerron
public import GRHPillars.APAverage
public import GRHPillars.APPrimes

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open Complex Filter MeasureTheory Set Metric
open scoped Topology Classical

open Sharp Contour

/-- A numerical upper bound, with no optimization of the constants in the disk estimate. -/
theorem psiConstant_le : psiConstant ≤ 10^17 := by
  have h : (1:ℝ)/12 ≤ Real.log (12/11) := by
    have h' := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 12/11)
    norm_num at h'
    linarith
  have h0 : 0 < Real.log (12/11) := by linarith
  have hr : (Real.log (12/11))⁻¹ ≤ 12 := by
    rw [← one_div,div_le_iff₀ h0]
    linarith
  have hp : pointConstant ≤ 1000000 := by
    unfold pointConstant logControlConstant
    linarith
  have hv : variationConstant ≤ 500000 := by
    have hc : Osc.countConstant ≤ 156 := by
      rw [Osc.countConstant,div_le_iff₀ h0]
      linarith
    have hm := mul_le_mul hc (show 2 * Real.pi ≤ 8 by linarith [Real.pi_lt_four])
      (by positivity) (by norm_num)
    unfold variationConstant Osc.errorConstant
    linarith
  unfold psiConstant prefixCost variationCost localCost
  linarith

/-- Chebyshev's ψ in every reduced class, including modulus one. -/
theorem proved_psi_ap (hg : PrimitiveGRH) (x q c : ℕ)
    (hx : 4 ≤ x) (hq : 1 ≤ q) (hqx : q ≤ x) (hc : c.Coprime q) :
    |progressionMass q c x - (x : ℝ) / q.totient| ≤
      psiConstant * Real.sqrt x * Real.log (3 * (x : ℝ)) ^ 2 :=
  psi_ap (character_bound hg) x q c hx hq hqx hc

theorem proved_psi_interval (hg : PrimitiveGRH)
    (N q c l u : ℕ) (hN : 4 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ N)
    (hc : Nat.Coprime c q) (hlu : l ≤ u) (hu : u ≤ N) :
    |progressionMass q c u - progressionMass q c l -
      ((u : ℝ) - l) / Nat.totient q| ≤ (8 * psiConstant) * Real.sqrt N * (Real.log N)^2 :=
  psi_ap_interval (character_bound hg) psiConstant_pos N q c l u hN hq hqN hc hlu hu

theorem proved_theta_ap (hg : PrimitiveGRH) (x q c : ℕ)
    (hx : 4 ≤ x) (hq : 1 ≤ q) (hqx : q ≤ x) (hc : c.Coprime q) :
    |progressionTheta q c x - (x : ℝ) / q.totient| ≤
      (psiConstant + 2) * Real.sqrt x * Real.log (3 * (x : ℝ)) ^ 2 :=
  theta_ap (character_bound hg) x q c hx hq hqx hc

theorem proved_theta_interval (hg : PrimitiveGRH)
    (N q c l u : ℕ) (hN : 4 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ N)
    (hc : Nat.Coprime c q) (hlu : l ≤ u) (hu : u ≤ N) :
    |progressionTheta q c u - progressionTheta q c l -
      ((u : ℝ) - l) / Nat.totient q| ≤ 8 * (psiConstant+2) * Real.sqrt N * (Real.log N)^2 := by
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hp := psiConstant_pos
  have h := theta_ap_uniform (character_bound hg) N q c
  rw [sub_div, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add
    (h u hN hq hqN hc hu) (h l hN hq hqN hc (hlu.trans hu))).trans ?_)
  rw [← two_mul]
  calc
    _ ≤ 2 * ((psiConstant+2) * Real.sqrt N * (2 * Real.log N)^2) := by
      have : 0 ≤ Real.log (3 * (N : ℝ)) := Real.log_nonneg (by linarith)
      gcongr
      exact log_three_mul_le hNr
    _ = _ := by ring

theorem short_size {x h : ℕ} (hh : (10:ℝ)^19 * Real.sqrt x * Real.log x ^ 2 ≤ (h:ℝ)) :
    (64 * (psiConstant + 2) + 1) * Real.sqrt x * Real.log x ^ 2 ≤ (h:ℝ) := by
  refine le_trans ?_ hh
  gcongr
  linarith [psiConstant_le]

theorem proved_prime_short_interval (hg : PrimitiveGRH) (x h : ℕ)
    (hx : 4 ≤ x) (hh : (10:ℝ)^19 * Real.sqrt x * Real.log x ^ 2 ≤ (h:ℝ)) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + h :=
  prime_short_interval (character_bound hg) psiConstant_pos x h hx (short_size hh)

theorem proved_primeCounting_short_interval (hg : PrimitiveGRH) (x h : ℕ)
    (hx : 4 ≤ x) (hh : (10:ℝ)^19 * Real.sqrt x * Real.log x ^ 2 ≤ (h:ℝ)) :
    0 < Nat.primeCounting (x + h) - Nat.primeCounting x :=
  primeCounting_short_interval (character_bound hg) psiConstant_pos x h hx (short_size hh)

theorem proved_bombieriVinogradov (hg : PrimitiveGRH) (x Q : ℕ) (hx : 4 ≤ x) (hQ : Q ≤ x) :
    ∑ q ∈ Finset.Icc 1 Q, maxProgressionError x q ≤
      psiConstant * Real.sqrt x * Q * Real.log (3 * (x : ℝ)) ^ 2 :=
  bombieriVinogradov (character_bound hg) x Q hx hQ

theorem proved_bombieriVinogradov_half (hg : PrimitiveGRH)
    (x : ℕ) (A : ℝ) (hx : 4 ≤ x) (hA : 0 ≤ A) :
    ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / Real.log (3 * (x : ℝ)) ^ A⌋₊, maxProgressionError x q ≤
      psiConstant * x / Real.log (3 * (x : ℝ)) ^ (A - 2) :=
  bombieriVinogradov_half (character_bound hg) psiConstant_pos x A hx hA

end
end GRHPillars
