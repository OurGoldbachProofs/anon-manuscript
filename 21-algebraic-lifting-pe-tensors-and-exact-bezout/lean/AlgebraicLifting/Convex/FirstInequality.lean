import AlgebraicLifting.Convex.Expansion
import AlgebraicLifting.Convex.BrunnMinkowski

/-! Coefficients at the right endpoint and the first Minkowski inequality. -/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Convex
open MeasureTheory Filter Topology Finset MixedVolume
open scoped Pointwise
open Function
variable {ι : Type} [Fintype ι]

theorem leading_nonneg {m k : ℕ} (hk : k ≤ m) (f : ℕ → ℝ)
    (h : ∀ t : ℝ, 0 < t → 0 ≤ ∑ j ∈ range (m+1), t^j * f j)
    (hz : ∀ j < k, f j = 0) : 0 ≤ f k := by
  let g := fun t : ℝ => ∑ j ∈ range (m+1), t^(j-k) * f j
  have he : g 0 = f k := by
    unfold g
    rw [sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_of_le hk))]
    · simp
    intro j _ hj
    rcases hj.lt_or_gt with h'|h'
    · rw [hz j h',mul_zero]
    rw [zero_pow (Nat.sub_pos_of_lt h').ne',zero_mul]
  rw [← he]
  have hc : Continuous g := by unfold g; fun_prop
  refine ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  apply nonneg_of_mul_nonneg_right _ (pow_pos hp k)
  unfold g
  rw [mul_comm,sum_mul]
  refine (h t hp).trans_eq (sum_congr rfl fun j _ => ?_)
  rcases lt_or_ge j k with hj|hj
  · simp [hz _ hj]
  rw [mul_right_comm,← pow_add,Nat.sub_add_cancel hj]

theorem compare_coeff {m k : ℕ} (hk : k ≤ m) (f g : ℕ → ℝ)
    (h : ∀ t : ℝ, 0 < t →
      (∑ j ∈ range (m+1), ↑(m.choose j) * t^j * f j) ≤
        ∑ j ∈ range (m+1), ↑(m.choose j) * t^j * g j)
    (hz : ∀ j < k, f j = g j) : f k ≤ g k := by
  have hp : (0:ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hk
  apply le_of_mul_le_mul_left _ hp
  apply sub_nonneg.mp
  apply leading_nonneg hk (fun j => ↑(m.choose j) * g j - ↑(m.choose j) * f j)
  · intro t ht
    apply (sub_nonneg.mpr (h t ht)).trans_eq
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  intro j hj; rw [hz j hj,sub_self]

def powerCoeff (m : ℕ) (x y : ℝ) (k : ℕ) : ℝ :=
  (m.factorial : ℝ) * y^k * x^(m-k)

theorem power_expand (m : ℕ) (x y t : ℝ) :
    ∑ j ∈ range (m+1), (m.choose j : ℝ) * t^j * powerCoeff m x y j =
      (m.factorial : ℝ) * (x+t*y)^m := by
  rw [add_comm x,add_pow,mul_sum]
  exact sum_congr rfl fun j _ => by rw [powerCoeff,mul_pow]; ring

variable [DecidableEq ι] {P Q : Set (ι → ℝ)}

theorem coeff_zero (p : Body P) (Q : Set (ι → ℝ)) :
    mixedCoeff P Q 0 = (Fintype.card ι).factorial * volume.real P := by
  have e : pattern P Q ∅ = fun _ => P := by ext i : 1; simp [pattern]
  simpa only [card_empty,e,mixedVolume_unmixed P p.convex p.ne] using mixedCoeff_card P Q ∅

theorem coeff_one (P Q : Set (ι → ℝ)) (i : ι) :
    mixedCoeff P Q 1 = mixedVolume (update (fun _ => P) i Q) := by
  have e : pattern P Q {i} = update (fun _ => P) i Q := by
    funext j; simp [pattern,Function.update_apply]
  simpa only [card_singleton,e] using mixedCoeff_card P Q {i}

omit [DecidableEq ι] in
theorem root_sum [Nonempty ι] (p : Body P) (q : Body Q) {t : ℝ} (ht : 0 ≤ t) :
    let m := Fintype.card ι
    (volume.real P ^ (m:ℝ)⁻¹ + t * volume.real Q ^ (m:ℝ)⁻¹)^m ≤ volume.real (P+t • Q) := by
  have h := brunn_minkowski p.compact (q.smul t).compact p.ne (q.smul t).ne
  rw [one_div,volume_dilate Q ht,Real.mul_rpow (by positivity) measureReal_nonneg,
    Real.pow_rpow_inv_natCast ht Fintype.card_ne_zero] at h
  exact (pow_le_pow_left₀ (by positivity) h _).trans_eq
    (Real.rpow_inv_natCast_pow measureReal_nonneg Fintype.card_ne_zero)

theorem minkowski_first_root [Nonempty ι] (p : Body P) (q : Body Q) :
    let m := Fintype.card ι
    (m.factorial:ℝ) * volume.real Q ^ (m:ℝ)⁻¹ *
      (volume.real P ^ (m:ℝ)⁻¹)^(m-1) ≤ mixedCoeff P Q 1 := by
  let m := Fintype.card ι
  let a := volume.real P ^ (m:ℝ)⁻¹
  let b := volume.real Q ^ (m:ℝ)⁻¹
  have H : powerCoeff m a b 1 ≤ mixedCoeff P Q 1 := by
    apply compare_coeff (show 1 ≤ m from Fintype.card_pos) _ _
    · intro t ht
      rw [power_expand,← volume_polynomial p q ht.le]
      exact mul_le_mul_of_nonneg_left (root_sum p q ht.le) (Nat.cast_nonneg _)
    intro j hj
    obtain rfl : j = 0 := by omega
    rw [powerCoeff,pow_zero,mul_one,Nat.sub_zero,coeff_zero p]
    exact congrArg ((m.factorial:ℝ) * ·)
      (Real.rpow_inv_natCast_pow measureReal_nonneg (show m ≠ 0 from Fintype.card_ne_zero))
  simpa only [powerCoeff,pow_one] using H

end AlgebraicLifting.Convex
