module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

public import GRHPillars.AuditInput

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open Filter
open scoped Topology

namespace MuTail

def M (x : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius n : ℝ)
def weight (j n : ℕ) : ℝ := (Real.log n)^j / n
def boundary (j n : ℕ) : ℝ := M n * weight j n
def difference (j n : ℕ) : ℝ := M n * (weight j n - weight j (n+1))

theorem abel (j Y K : ℕ) :
    ∑ n ∈ Finset.range K, muMoment j (Y+1+n) =
      boundary j (Y+K) - boundary j Y + ∑ n ∈ Finset.range K, difference j (Y+n) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Nat.add_assoc,
      show Y+1+K = Y+K+1 by omega]
    unfold boundary difference muMoment weight
    rw [show M (Y+K+1) = M (Y+K) + ArithmeticFunction.moebius (Y+K+1) from
      Finset.sum_Icc_succ_top (by omega) (fun n => (ArithmeticFunction.moebius n : ℝ))]
    ring

theorem log_step {x : ℝ} (hx : 1 ≤ x) :
    |Real.log (x+1) - Real.log x| ≤ 1 / x := by
  have hp : 0 < x := by linarith
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hp (by linarith))),
    ← Real.log_div (by positivity) hp.ne']
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)

theorem weight_le {j n : ℕ} (hj : j ≤ 1) (hn : 1 ≤ n) :
    |weight j n| ≤ (1 + Real.log n) / n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.log_nonneg hn'
  unfold weight
  simp only [abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  interval_cases j <;> simp [abs_of_nonneg h, h]

theorem weight_step {j n : ℕ} (hj : j ≤ 1) (hn : 1 ≤ n) :
    |weight j n - weight j (n+1)| ≤ (1 + Real.log n) / n / n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  have hl := Real.log_nonneg hn'
  unfold weight
  rw [Nat.cast_add, Nat.cast_one]
  calc
    _ = |(Real.log n)^j / n - ((Real.log ((n : ℝ)+1))^j - (Real.log n)^j)| /
        ((n : ℝ)+1) := by
      conv_rhs => rhs; rw [← abs_of_pos (show 0 < (n : ℝ)+1 by positivity)]
      rw [← abs_div]
      congr 1
      field_simp
      ring
    _ ≤ (1 + Real.log n) / n / ((n : ℝ)+1) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      interval_cases j
      · simp only [pow_zero, sub_self, sub_zero, abs_of_pos (by positivity : 0 < 1 / (n : ℝ))]
        exact div_le_div_of_nonneg_right (by linarith) hp.le
      · simp only [pow_one]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (div_nonneg hl hp.le)]
        exact (add_le_add le_rfl (log_step hn')).trans_eq (by ring)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hp (by linarith)

/-- Split the available exponent into the Mertens loss, the logarithm,
and a positive margin for summability after extracting the tail factor. -/
theorem envelope (hm : MertensBound) {σ : ℝ} (hσ : σ < 1/2) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      |M n| * ((1 + Real.log n) / n) ≤ C * (n : ℝ)^(-σ-ε) := by
  let ε := (1/2 - σ) / 3
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨D, hD, hM⟩ := hm ε he
  refine ⟨ε, D * (1 + 1/ε), he, by positivity, ?_⟩
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  have hl := Real.log_nonneg hn'
  have hlog : 1 + Real.log n ≤ (1 + 1/ε) * (n : ℝ)^ε :=
    (add_le_add (Real.one_le_rpow hn' he.le) (Real.log_le_rpow_div hp.le he)).trans_eq (by ring)
  calc
    _ ≤ D * (n : ℝ)^(1/2 + ε) * (((1 + 1/ε) * (n : ℝ)^ε) / n) := by
      apply mul_le_mul (hM n hn) _ (by positivity) (by positivity)
      exact div_le_div_of_nonneg_right hlog hp.le
    _ = _ := by
      rw [show -σ-ε = (1/2 + ε) + ε - 1 by unfold ε; ring,
        Real.rpow_sub_one hp.ne', Real.rpow_add hp (1/2+ε) ε]
      ring

theorem bounds (hm : MertensBound) {σ : ℝ} (hs : 0 < σ) (hu : σ < 1/2) :
    ∃ C : ℝ, ∃ g : ℕ → ℝ, 0 < C ∧ Summable g ∧ (∀ n, 0 ≤ g n) ∧
      ∀ j Y : ℕ, j ≤ 1 → 1 ≤ Y →
      |boundary j Y| ≤ C * (Y : ℝ)^(-σ) ∧
      ∀ n : ℕ, ‖difference j (Y+n)‖ ≤ C * (Y : ℝ)^(-σ) * g n := by
  obtain ⟨ε, C, he, hc, h⟩ := envelope hm hu
  have hg : Summable (fun n : ℕ => (n : ℝ)^(-ε-1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine ⟨C, fun n => ((n+1 : ℕ) : ℝ)^(-ε-1), hc,
    (summable_nat_add_iff 1).mpr hg, fun n => by positivity, ?_⟩
  intro j Y hj hY
  have hY' : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  constructor
  · rw [boundary, abs_mul]
    exact (mul_le_mul_of_nonneg_left (weight_le hj hY) (abs_nonneg _)).trans
      ((h Y hY).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hY' (by linarith)) hc.le))
  intro n
  let x := Y+n
  have hx : 1 ≤ x := by unfold x; omega
  have hp : 0 < (x : ℝ) := by exact_mod_cast hx
  rw [Real.norm_eq_abs, difference, abs_mul]
  calc
    _ ≤ |M x| * ((1 + Real.log x) / x / x) :=
        mul_le_mul_of_nonneg_left (weight_step hj hx) (abs_nonneg _)
    _ ≤ C * (x : ℝ)^(-σ-ε) / x := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (h x hx) hp.le
    _ = C * (x : ℝ)^(-σ) * (x : ℝ)^(-ε-1) := by
      rw [sub_eq_add_neg (-σ), Real.rpow_add hp, Real.rpow_sub_one hp.ne']
      ring
    _ ≤ _ := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · apply mul_le_mul_of_nonneg_left _ hc.le
        exact Real.rpow_le_rpow_of_nonpos (by linarith)
          (Nat.cast_le.mpr (by unfold x; omega)) (by linarith)
      · exact Real.rpow_le_rpow_of_nonpos (by positivity)
          (Nat.cast_le.mpr (by unfold x; omega)) (by linarith)

theorem boundary_zero {C σ : ℝ} {j : ℕ} (hs : 0 < σ)
    (h : ∀ n : ℕ, 1 ≤ n → |boundary j n| ≤ C * (n : ℝ)^(-σ)) :
    Tendsto (boundary j) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => C * (n : ℝ)^(-σ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop).const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun n => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs]
  exact h n hn

theorem difference_sum {j Y : ℕ} {D : ℝ} {g : ℕ → ℝ} (hg : Summable g)
    (h : ∀ n : ℕ, ‖difference j (Y+n)‖ ≤ D * g n) :
    ∃ s : ℝ, Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, difference j (Y+n)) atTop
      (𝓝 s) ∧ |s| ≤ D * (∑' n, g n) := by
  have ha : Summable (fun n => difference j (Y+n)) :=
    Summable.of_norm_bounded (hg.mul_left D) h
  refine ⟨_, ha.hasSum.tendsto_sum_nat, ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm ha.norm).trans
    ((ha.norm.tsum_le_tsum h (hg.mul_left D)).trans_eq (hg.tsum_mul_left D))

end MuTail

open MuTail

theorem MertensBound.momentBound (hm : MertensBound) (σ : ℝ) (hs : 0 < σ) (hu : σ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ MomentBound C σ := by
  obtain ⟨C, g, hC, hg, hgn, h⟩ := bounds hm hs hu
  have ht : 0 ≤ ∑' n, g n := tsum_nonneg hgn
  refine ⟨C * (1 + ∑' n, g n), by positivity, ?_⟩
  intro j Y hj hY
  have hb := boundary_zero hs (fun n hn => (h j n hj hn).1)
  obtain ⟨s, hlim, hs'⟩ := difference_sum hg (h j Y hj hY).2
  have htop : Tendsto (fun k : ℕ => Y+k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left k Y) tendsto_id
  refine ⟨0 - boundary j Y + s, ?_, ?_⟩
  · exact (((hb.comp htop).sub_const _).add hlim).congr'
      (.of_forall fun k => (MuTail.abel j Y k).symm)
  · refine (abs_add_le _ _).trans ?_
    rw [zero_sub, abs_neg]
    exact (add_le_add (h j Y hj hY).1 hs').trans_eq (by ring)

/-- No power of the logarithm with natural exponent restores absolute convergence. -/
theorem muMoment_not_summable_all (j Y : ℕ) :
    ¬ Summable (fun n : ℕ => muMoment j (Y+1+n)) := by
  intro h
  apply muMoment_not_summable (Y+2)
  have h' : Summable (fun n : ℕ => muMoment j (Y+2+1+n)) :=
    ((summable_nat_add_iff 2).mpr h).congr fun n => congrArg (muMoment j) (by omega)
  apply Summable.of_norm_bounded h'.abs
  intro n
  let m := Y+2+1+n
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by unfold m; omega)
  have hl : 1 ≤ Real.log m := (Real.le_log_iff_exp_le (by linarith)).mpr
    (Real.exp_one_lt_three.le.trans h3)
  change ‖muMoment 0 m‖ ≤ |muMoment j m|
  simp only [Real.norm_eq_abs, muMoment, pow_zero, mul_one, abs_div, abs_mul, abs_pow]
  refine div_le_div_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg _) ?_) (abs_nonneg _)
  exact one_le_pow₀ (hl.trans (le_abs_self _))

theorem MomentBound.conditional {C σ : ℝ} (hm : MomentBound C σ) (j : ℕ) (hj : j ≤ 1) :
    (∃ s : ℝ, Tendsto (fun K : ℕ => ∑ n ∈ Finset.Icc 1 K, muMoment j n) atTop (𝓝 s)) ∧
    ¬ Summable (fun n : ℕ => muMoment j (1+n)) := by
  refine ⟨?_, muMoment_not_summable_all j 0⟩
  obtain ⟨t, ht, _⟩ := hm j 1 hj le_rfl
  refine ⟨muMoment j 1 + t, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
  apply (ht.const_add _).congr'
  apply Eventually.of_forall
  intro K
  change muMoment j 1 + ∑ n ∈ Finset.range K, muMoment j (1+1+n) =
    ∑ n ∈ Finset.Icc 1 (K+1), muMoment j n
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ← add_assoc, ih,
      show 1+1+K = K.succ+1 by omega]

end
end GRHPillars
