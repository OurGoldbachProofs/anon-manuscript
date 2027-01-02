module
public import SparseProgressionsJ4.Defs
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace SparseProgressionsJ4
noncomputable section

theorem groupSum {r A : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (ha : 0 ≤ A)
    (n : ℕ) (b : ℕ → ℝ) (hb : ∀ i < n, b i ≤ A*r^i) :
    ∑ i ∈ Finset.range n, b i ≤ A/(1-r) := by
  apply (Finset.sum_le_sum (s := Finset.range n)
    (fun i hi => hb i (Finset.mem_range.mp hi))).trans
  rw [← Finset.mul_sum, le_div_iff₀ (by linarith), mul_assoc, geom_sum_mul_neg]
  exact mul_le_of_le_one_right ha (by simp [pow_nonneg hr])

-- Row magnitudes split at the fourth-moment cutoff, then by dyadic size.
theorem restricted {α : Type} (s : Finset α) (x : α → ℝ) (bin : α → ℕ)
    (n : ℕ) {A r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (ha : 0 ≤ A)
    (cover : ∀ j ∈ s, bin j < n)
    (bands : ∀ i < n, ∑ j ∈ s with bin j = i, x j ^ 2 ≤ A * r^i) :
    ∑ j ∈ s, x j ^ 2 ≤ A/(1-r) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := bin) (t := Finset.range n)
    (fun j hj => Finset.mem_range.mpr (cover j hj))]
  exact groupSum hr hr' ha n _ bands

theorem discard {α : Type} (s : Finset α) (x : α → ℝ) {w : ℝ} (hw : 0 < w) :
    ∑ j ∈ s with w < |x j|, x j ^ 2 ≤ (∑ j ∈ s, x j ^ 4) / w^2 := by
  rw [le_div_iff₀ (by positivity), Finset.sum_mul]
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun j => w < |x j|) s)
    (f := fun j => x j ^ 4) (by intros; positivity)).trans'
  apply Finset.sum_le_sum
  intro i hi
  have h := pow_le_pow_left₀ hw.le (Finset.mem_filter.mp hi).2.le 2
  rw [sq_abs] at h
  convert mul_le_mul_of_nonneg_left h (sq_nonneg (x i)) using 1
  ring

theorem exponentCover {d a : ℝ} (hd : 2/5 ≤ d) (hd' : d ≤ 3/5) (ha : 4/5 ≤ a) :
    let σ := 1/5 + (d-2/5)/4
    ∃ k : ℕ, 1 ≤ k ∧ (2*k*d+σ)/2 ≤ a ∧ a ≤ 1-σ+2*k*(d-σ) := by
  let σ := 1/5 + (d-2/5)/4
  have hpos : 0 < 2*(d-σ) := by unfold σ; linarith
  have ex : ∃ n : ℕ, a ≤ 1-σ+2*((n:ℝ)+1)*(d-σ) := by
    obtain ⟨n,hn⟩ := exists_nat_gt ((a-1+σ)/(2*(d-σ)))
    rw [div_lt_iff₀ hpos] at hn
    exact ⟨n, by linarith⟩
  let n := Nat.find ex
  refine ⟨n+1, by omega, ?_, by push_cast; exact Nat.find_spec ex⟩
  change (2*((n+1:ℕ):ℝ)*d+σ)/2 ≤ a
  cases hn : n with
  | zero => norm_num; unfold σ; linarith
  | succ m =>
    have h := Nat.find_min ex (show m < n by omega)
    push_cast
    have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (show 0 ≤ d-2*σ by unfold σ; linarith)
    unfold σ at *
    linarith

theorem rateIdentity {v : ℝ} (hv : 0 < v) (h : v ≤ 1) :
    Real.log (3/v) * (v/Real.log (3/v))^(1/5 : ℝ) = rate v := by
  have hl := Real.log_pos (show 1 < 3/v by rw [lt_div_iff₀ hv]; linarith)
  rw [Real.div_rpow hv.le hl.le, rate, show (4/5:ℝ) = 1-1/5 by norm_num,
    Real.rpow_sub hl, Real.rpow_one]
  ring

theorem rateLimit {v : ℕ → ℝ} (hv : ∀ n, 0 < v n)
    (lim : Filter.Tendsto v Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => coarse (v n)) Filter.atTop (nhds 0) := by
  have hp : Filter.Tendsto v Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim, Filter.Eventually.of_forall hv⟩
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ) < 1/7 by norm_num)).comp hp
  have g := (lim.rpow_const (p := (1/7:ℝ)) (Or.inr (by norm_num))).const_mul (Real.log 2)
  have t := g.sub h
  simp only [Real.zero_rpow (show (1/7:ℝ) ≠ 0 by norm_num), mul_zero, sub_zero] at t
  refine t.congr (fun n => ?_)
  simp only [Function.comp_apply, coarse, Real.log_div (by norm_num : (2:ℝ) ≠ 0) (hv n).ne']
  ring

theorem compareRate {v : ℝ} (hv : 0 < v) (h : v ≤ 1) : rate v ≤ 2 * coarse v := by
  have h2 := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show 2 ≤ 2/v by rw [le_div_iff₀ hv]; linarith)
  have h3 := Real.log_pos (show 1 < 3/v by rw [lt_div_iff₀ hv]; linarith)
  have hb : Real.log (3/v) ^ (4/5:ℝ) ≤ 2 * Real.log (2/v) := by
    by_cases hg : 1 ≤ Real.log (3/v)
    · have he := Real.log_le_log (by norm_num : (0:ℝ) < 3)
        (show (3:ℝ) ≤ 2*2 by norm_num)
      rw [Real.log_mul (by norm_num) (by norm_num)] at he
      apply (Real.rpow_le_rpow_of_exponent_le hg (show (4/5:ℝ) ≤ 1 by norm_num)).trans
      rw [Real.rpow_one, Real.log_div (by norm_num) hv.ne', Real.log_div (by norm_num) hv.ne']
      linarith [Real.log_nonpos hv.le h]
    · apply (Real.rpow_le_one h3.le (le_of_not_ge hg) (by norm_num : (0:ℝ) ≤ 4/5)).trans
      linarith [Real.log_two_gt_d9]
  rw [rate, coarse, mul_left_comm (2:ℝ)]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hv h (by norm_num)) hb
    (by positivity) (by positivity)

theorem parameterLimit (L T J : ℕ → ℝ) (hl : ∀ n, 0 < L n) (ht : ∀ n, 0 < T n)
    (hj : ∀ n, 0 < J n)
    (lim : Filter.Tendsto (fun n => L n * T n ^ 2 / J n ^ 4) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n => J n ^ 2 / (T n * Real.sqrt (L n))) Filter.atTop (nhds 0) := by
  have g := (Filter.Tendsto.inv_tendsto_atTop lim).sqrt
  rw [Real.sqrt_zero] at g
  apply g.congr
  intro n
  have := hl n
  have := ht n
  have := hj n
  change Real.sqrt ((L n * T n ^ 2 / J n ^ 4)⁻¹) = _
  rw [inv_div]
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (hl n).le, Real.sqrt_sq (ht n).le,
    show J n ^ 4 = (J n ^ 2)^2 by ring, Real.sqrt_sq (sq_nonneg _), mul_comm]

end
end SparseProgressionsJ4
