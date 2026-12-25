module

public import GRHPillars.TwistedMertens
public import GRHPillars.Mobius

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open Finset Filter Complex
open scoped Topology

/-- For bounded nonnegative singular values, the imposed trace summability
suffices for all the sums of squares as well. -/
theorem squared_series_summable {a : ℕ → ℝ} {M : ℝ} (ha : Summable a)
    (h : ∀ n, 0 ≤ a n ∧ a n ≤ M) : Summable (fun n => a n ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) (ha.mul_left M)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h n).2 (h n).1

/-- The unconditional sum used in the transfer premise takes its default value. -/
theorem muMoment_tsum_zero (j Y : ℕ) : (∑' n, muMoment j (Y+1+n)) = 0 :=
  tsum_eq_zero_of_not_summable (muMoment_not_summable_all j Y)

theorem moebius_ordered_zero (hg : PrimitiveGRH) :
    Tendsto (fun K : ℕ => ∑ n ∈ Icc 1 K, muMoment 0 n) atTop (𝓝 0) := by
  have h := (continuous_re.tendsto _).comp (moebius_principal_series_one hg 1)
  have he (K : ℕ) : ((∑ n ∈ Icc 1 K, muMoment 0 n : ℝ) : ℂ) =
      ∑ n ∈ Icc 1 K, (1 : DirichletCharacter ℂ 1) n * (ArithmeticFunction.moebius n : ℂ) / n := by
    simp [muMoment]
  simp only [Function.comp_def, ← he, ofReal_re, zero_re] at h
  exact h

/-- Removing the first term changes the ordered value to minus one. -/
theorem muMoment_first_tail (hg : PrimitiveGRH) :
    Tendsto (fun K : ℕ => ∑ n ∈ range K, muMoment 0 (1+1+n)) atTop (𝓝 (-1)) := by
  have h := ((tendsto_add_atTop_iff_nat 1).mpr (moebius_ordered_zero hg)).sub_const 1
  rw [zero_sub] at h
  apply h.congr'
  filter_upwards with K
  induction K with
  | zero => simp [muMoment]
  | succ K ih =>
    rw [sum_Icc_succ_top (by omega), sum_range_succ, add_sub_right_comm, ih,
      show 1+1+K = K.succ+1 by omega]

end
end GRHPillars
