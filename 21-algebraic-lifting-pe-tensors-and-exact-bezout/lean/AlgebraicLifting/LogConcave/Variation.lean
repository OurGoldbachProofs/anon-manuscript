import AlgebraicLifting.LogConcave.Sequence

/-! The first variation is a right derivative, also for sets of zero volume. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex Function
open scoped Pointwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P Q R X Y Z : Set (ι → ℝ)} {i j : ι}


def variation (P Q : Set (ι → ℝ)) := (Fintype.card ι : ℝ) * term P Q 1

theorem volume_expansion (p : Body P) (q : Body Q) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (P + t • Q) =
      ∑ k ∈ range (Fintype.card ι + 1), (↑((Fintype.card ι).choose k) : ℝ) * t^k * term P Q k := by
  apply mul_left_cancel₀ (show ((Fintype.card ι).factorial : ℝ) ≠ 0 by positivity)
  rw [volume_polynomial p q ht, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [term, mul_left_comm, mul_div_cancel₀ _ (by positivity)]

def quotient (P Q : Set (ι → ℝ)) (t : ℝ) :=
  ∑ k ∈ range (Fintype.card ι), (↑((Fintype.card ι).choose (k+1)) : ℝ) * t^k * term P Q (k+1)

theorem quotient_eq (p : Body P) (q : Body Q) {t : ℝ} (ht : 0 < t) :
    quotient P Q t = (volume.real (P + t • Q) - volume.real P) / t := by
  rw [eq_div_iff ht.ne', volume_expansion p q ht.le, sum_range_succ',
    Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, one_mul, term_zero p,
    add_sub_cancel_right, quotient, sum_mul]
  exact sum_congr rfl fun k _ => by rw [pow_succ]; ring

theorem quotient_zero [Nonempty ι] (P Q : Set (ι → ℝ)) : quotient P Q 0 = variation P Q := by
  unfold quotient
  rw [sum_eq_single_of_mem 0 (mem_range.mpr Fintype.card_pos)]
  · simp [variation]
  intro k _ hk
  rw [zero_pow hk, mul_zero, zero_mul]

theorem first_variation [Nonempty ι] (p : Body P) (q : Body Q) :
    Tendsto (fun t : ℝ => (volume.real (P + t • Q) - volume.real P) / t)
      (𝓝[>] 0) (𝓝 (variation P Q)) := by
  have hc : Continuous (quotient P Q) := by unfold quotient; fun_prop
  rw [← quotient_zero]
  refine hc.continuousWithinAt.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact quotient_eq p q ht

theorem isoperimetric [Nonempty ι] (p : Body P) (q : Body Q) :
    let m := Fintype.card ι
    (m : ℝ)^m * volume.real P ^ (m-1) * volume.real Q ≤ variation P Q ^ m := by
  dsimp only
  rw [variation, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (minkowski_power p q) (by positivity)

end AlgebraicLifting.LogConcave
