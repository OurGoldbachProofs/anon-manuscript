module

public import GRHPillars.TwistPerron

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars.Twist
noncomputable section
open Complex Filter Finset
open scoped Topology

/-- The weight for Abel summation along the real axis. -/
def weight (s : ℝ) (n : ℕ) : ℝ := (n : ℝ)^(-s)

/-- Uniform estimate all the way down to the boundary of absolute convergence. -/
theorem weight_step {s : ℝ} (hs : 1 ≤ s) (hu : s ≤ 2) {n : ℕ} (hn : 1 ≤ n) :
    |weight s n - weight s (n+1)| ≤ weight s n * (2 / n) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm : weight s (n+1) ≤ weight s n :=
    Real.rpow_le_rpow_of_nonpos hp (Nat.cast_le.mpr (Nat.le_succ _)) (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hm)]
  have he : weight s (n+1) = weight s n * ((n : ℝ) / (n+1))^s := by
    rw [weight, weight, Nat.cast_add, Nat.cast_one,
      Real.div_rpow hp.le (by positivity), Real.rpow_neg hp.le,
      Real.rpow_neg (by positivity), ← mul_div_assoc,
      inv_mul_cancel₀ (by positivity), one_div]
  rw [he, ← mul_one_sub]
  apply mul_le_mul_of_nonneg_left _ (by unfold weight; positivity)
  have hr := Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < (n : ℝ) / (n+1))
    (by rw [div_le_one (by positivity)]; linarith) hu
  rw [Real.rpow_two] at hr
  refine (sub_le_sub_left hr 1).trans ?_
  field_simp
  nlinarith only [hp]

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

def prefixSum (n : ℕ) : ℂ := ∑ i ∈ Icc 1 n, coeff χ i

def weighted (s : ℝ) (n : ℕ) : ℂ :=
  ∑ i ∈ Icc 1 n, coeff χ i * (weight s i : ℂ)

def edge (s : ℝ) (n : ℕ) : ℂ := prefixSum χ n * (weight s n : ℂ)

def step (s : ℝ) (n : ℕ) : ℂ :=
  prefixSum χ n * ((weight s n - weight s (n+1) : ℝ) : ℂ)

theorem abel (s : ℝ) {Y K : ℕ} (hk : Y ≤ K) :
    weighted χ s K - weighted χ s Y =
      edge χ s K - edge χ s Y + ∑ n ∈ Ico Y K, step χ s n := by
  induction K, hk using Nat.le_induction with
  | base => simp
  | succ K hk ih =>
    rw [sum_Ico_succ_top hk]
    rw [show weighted χ s (K+1) = weighted χ s K + coeff χ (K+1) * weight s (K+1) from
      sum_Icc_succ_top (by omega) (fun n => coeff χ n * (weight s n : ℂ))]
    rw [add_sub_right_comm, ih]
    unfold edge step
    rw [show prefixSum χ (K+1) = prefixSum χ K + coeff χ (K+1) from
      sum_Icc_succ_top (by omega) (coeff χ), Complex.ofReal_sub]
    ring

theorem edge_le {D σ η s : ℝ} (hD : 0 < D) (hσ : 0 < σ)
    (hs : 1 ≤ s)
    (h : ∀ n : ℕ, 1 ≤ n → ‖prefixSum χ n‖ ≤ D * (n : ℝ)^(1-σ-η))
    {Y n : ℕ} (hY : 1 ≤ Y) (hn : Y ≤ n) :
    ‖edge χ s n‖ ≤ D * (Y : ℝ)^(-σ) * (n : ℝ)^(-η) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hY.trans hn
  rw [edge, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (by unfold weight; positivity : 0 ≤ weight s n)]
  calc
    _ ≤ D * (n : ℝ)^(1-σ-η) * (n : ℝ)^(-1 : ℝ) :=
      mul_le_mul (h n (hY.trans hn)) (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hY.trans hn) (neg_le_neg hs)) (by positivity)
        (by positivity)
    _ = D * (n : ℝ)^(-σ) * (n : ℝ)^(-η) := by
      rw [mul_assoc, mul_assoc, ← Real.rpow_add hp, ← Real.rpow_add hp]
      ring_nf
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hY) (Nat.cast_le.mpr hn)
          (neg_nonpos.mpr hσ.le)) hD.le) (by positivity)

theorem step_le {D σ η s : ℝ} (hD : 0 < D) (hσ : 0 < σ)
    (hs : 1 ≤ s) (hu : s ≤ 2)
    (h : ∀ n : ℕ, 1 ≤ n → ‖prefixSum χ n‖ ≤ D * (n : ℝ)^(1-σ-η))
    {Y n : ℕ} (hY : 1 ≤ Y) (hn : Y ≤ n) :
    ‖step χ s n‖ ≤ 2 * D * (Y : ℝ)^(-σ) * (n : ℝ)^(-η-1) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hY.trans hn
  rw [step, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ‖prefixSum χ n‖ * (weight s n * (2 / n)) :=
      mul_le_mul_of_nonneg_left (weight_step hs hu (hY.trans hn)) (norm_nonneg _)
    _ = ‖edge χ s n‖ * (2 / n) := by
      rw [edge, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (by unfold weight; positivity : 0 ≤ weight s n), mul_assoc]
    _ ≤ D * (Y : ℝ)^(-σ) * (n : ℝ)^(-η) * (2 / n) :=
      mul_le_mul_of_nonneg_right (edge_le χ hD hσ hs h hY hn) (by positivity)
    _ = _ := by rw [Real.rpow_sub_one hp.ne']; ring

/-- Summability is used only for the majorant, with positive exponent margin η. -/
def tailCost (η : ℝ) : ℝ := 2 * (1 + ∑' n : ℕ, (n : ℝ)^(-η-1))

theorem tailCost_pos {η : ℝ} (hη : 0 < η) : 0 < tailCost η := by
  unfold tailCost
  have hg : Summable (fun n : ℕ => (n : ℝ)^(-η-1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have ht := hg.sum_le_tsum ∅ (fun _ _ => by positivity)
  rw [sum_empty] at ht
  positivity

theorem finite_tail {D σ η s : ℝ} (hD : 0 < D) (hσ : 0 < σ) (hη : 0 < η)
    (hs : 1 ≤ s) (hu : s ≤ 2)
    (h : ∀ n : ℕ, 1 ≤ n → ‖prefixSum χ n‖ ≤ D * (n : ℝ)^(1-σ-η))
    {Y K : ℕ} (hY : 1 ≤ Y) (hk : Y ≤ K) :
    ‖weighted χ s K - weighted χ s Y‖ ≤ tailCost η * D * (Y : ℝ)^(-σ) := by
  let g := fun n : ℕ => (n : ℝ)^(-η-1)
  have hg : Summable g := Real.summable_nat_rpow.mpr (by linarith)
  have he (n : ℕ) (hn : Y ≤ n) : ‖edge χ s n‖ ≤ D * (Y : ℝ)^(-σ) :=
    (edge_le χ hD hσ hs h hY hn).trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hY.trans hn) (neg_nonpos.mpr hη.le)))
  have ht : ‖∑ n ∈ Ico Y K, step χ s n‖ ≤
      2 * D * (Y : ℝ)^(-σ) * ∑' n, g n := by
    apply (norm_sum_le _ _).trans
    refine (sum_le_sum fun n hn => step_le χ hD hσ hs hu h hY (mem_Ico.mp hn).1).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ fun _ _ => by positivity)
      (by positivity)
  rw [abel χ s hk]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add (he K hk) (he Y le_rfl))) ht).trans_eq ?_)
  unfold g tailCost
  ring

theorem weighted_at_one (K : ℕ) :
    weighted χ 1 K = ∑ n ∈ Icc 1 K, coeff χ n / n := by
  simp [weighted, weight, Real.rpow_neg_one, div_eq_mul_inv]

theorem weighted_continuous (K : ℕ) : ContinuousAt (fun s => weighted χ s K) 1 := by
  unfold weighted
  apply tendsto_finsetSum
  intro n hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have hc : ContinuousAt (fun s : ℝ => weight s n) 1 :=
    continuousAt_const.rpow continuousAt_id.neg (.inl hp.ne')
  exact (continuous_ofReal.continuousAt.comp hc).tendsto.const_mul _

variable [NeZero q]

/-- On the open right half-plane, the ordered sums agree with the value of the
absolutely convergent series. -/
theorem weighted_limit {s : ℝ} (hs : 1 < s) :
    Tendsto (weighted χ s) atTop (𝓝 (charInv χ s)) := by
  have hr : 1 < (s : ℂ).re := hs
  have hS : Summable (LSeries.term (coeff χ) s) := summable χ hr
  rw [← series_eq χ hr]
  apply ((tendsto_add_atTop_iff_nat 1).mpr hS.hasSum.tendsto_sum_nat).congr'
  filter_upwards with K
  rw [Nat.range_succ_eq_Icc_zero, ← insert_Icc_add_one_left_eq_Icc (Nat.zero_le K),
    sum_insert (by simp), LSeries.term_zero, zero_add, zero_add]
  refine sum_congr rfl fun n hn => ?_
  rw [LSeries.term_def₀ (show coeff χ 0 = 0 by simp [coeff]), weight,
    Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast, Complex.ofReal_neg]

/-- First let K tend to infinity at each real s > 1. Then take the one-sided
limit s → 1. The finite-tail majorant is independent of both K and s. -/
theorem tail_at_one (hg : PrimitiveGRH) {D σ η : ℝ} (hD : 0 < D) (hσ : 0 < σ) (hη : 0 < η)
    (h : ∀ n : ℕ, 1 ≤ n → ‖prefixSum χ n‖ ≤ D * (n : ℝ)^(1-σ-η))
    {Y : ℕ} (hY : 1 ≤ Y) :
    ‖charInv χ 1 - ∑ n ∈ Icc 1 Y, coeff χ n / n‖ ≤ tailCost η * D * (Y : ℝ)^(-σ) := by
  have hi : ContinuousAt (fun s : ℝ => charInv χ s) 1 :=
    (analyticAt_charInv hg χ (s := ((1:ℝ) : ℂ)) (by norm_num)).continuousAt.comp
      continuous_ofReal.continuousAt
  rw [← weighted_at_one, ← Complex.ofReal_one]
  apply le_of_tendsto (((hi.sub (weighted_continuous χ Y)).norm).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 1)))
  filter_upwards [eventually_mem_nhdsWithin, (eventually_lt_nhds (show (1:ℝ) < 2 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with s hs hu
  apply le_of_tendsto (((weighted_limit χ hs).sub_const (weighted χ s Y)).norm)
  filter_upwards [eventually_ge_atTop Y] with K hk
  exact finite_tail χ hD hσ hη (le_of_lt hs) hu.le h hY hk

end
end GRHPillars.Twist
