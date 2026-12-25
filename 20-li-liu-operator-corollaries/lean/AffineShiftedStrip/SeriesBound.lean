import AffineShiftedStrip.Series

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AffineShiftedStrip
open Finset

namespace Singular
open PowerSeries
open scoped Classical

/-- We only count the places of norm at least three. -/
def cost (Q : ℝ) := 1 / (Q-2)

theorem cost_nonneg {Q : ℝ} (h : 3 ≤ Q) : 0 ≤ cost Q :=
  div_nonneg zero_le_one (by linarith)

theorem degree_cost {Q k j : ℝ} (hQ : 3 ≤ Q)
    (hj : 1 ≤ j) (h : k*j ≤ Q) :
    k * cost Q ≤ 1/j + 6/Q := by
  have hp : 0 < Q := by linarith
  have hm : 0 < Q - 2 := by linarith
  have hj' : 0 < j := by linarith
  calc
    _ ≤ (Q/j) * cost Q :=
      mul_le_mul_of_nonneg_right ((le_div_iff₀ hj').mpr h) (cost_nonneg hQ)
    _ = 1/j + 2/(j*(Q-2)) := by unfold cost; field_simp; ring
    _ ≤ 1/j + 6/Q := by
      apply add_le_add_right
      rw [div_le_div_iff₀ (by positivity) hp]
      nlinarith only [hQ,mul_nonneg (sub_nonneg.mpr hj) hm.le]

variable {ι : Type*} {q : ℕ} {j : ι → ℕ}

/-- The elementary finite prime count j π_q(j) ≤ q^j. -/
def CountBound (q : ℕ) (j : ι → ℕ) (s : Finset ι) : Prop :=
  ∀ n, (s.filter fun i => j i = n).card * n ≤ q^n

theorem subset_count {s t : Finset ι} (hs : CountBound q j s) (ht : t ⊆ s) :
    CountBound q j t := fun n => (Nat.mul_le_mul_right n
      (card_le_card (filter_subset_filter _ ht))).trans (hs n)

theorem small_cost (hq : 2 ≤ q) {u : ℕ} {s : Finset ι}
    (hs : CountBound q j s) (hj : ∀ i ∈ s, j i ∈ Icc 1 u)
    (hQ : ∀ i ∈ s, 3 ≤ (q:ℝ)^(j i)) :
    ∑ i ∈ s, cost ((q:ℝ)^j i) ≤ 13 + Real.log u := by
  rw [← sum_fiberwise_of_maps_to hj (fun i => cost ((q:ℝ)^j i))]
  calc
    _ ≤ ∑ n ∈ Icc 1 u, (1/(n:ℝ) + 6 * (1/2:ℝ)^n) := by
      apply sum_le_sum
      intro n hn
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      by_cases he : (s.filter (fun i => j i = n)).Nonempty
      · obtain ⟨x,hx⟩ := he
        have hx' := hQ x (mem_filter.mp hx).1
        rw [(mem_filter.mp hx).2] at hx'
        rw [sum_congr rfl (fun i hi => congrArg (fun e : ℕ => cost ((q:ℝ)^e))
          (mem_filter.mp hi).2),sum_const,nsmul_eq_mul]
        refine (degree_cost hx' hn' (by exact_mod_cast hs n)).trans ?_
        rw [div_pow,one_pow,mul_one_div]
        have hqr : (2:ℝ) ≤ q := by exact_mod_cast hq
        exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_left₀ (by norm_num) hqr _)) _
      · rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
        positivity
    _ ≤ 13 + Real.log u := by
      rw [sum_add_distrib,← mul_sum]
      have hh := harmonic_le_one_add_log u
      rw [harmonic_eq_sum_Icc] at hh
      push_cast at hh
      have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).sum_le_tsum (Icc 1 u) (fun i _ => by positivity)
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hg
      norm_num at hg
      simp only [one_div]
      linarith

theorem large_cost (hq : 2 ≤ q) {d u : ℕ} {s : Finset ι}
    (hd : s.card ≤ d) (hu : d + 2 ≤ q^u) (hj : ∀ i ∈ s, u < j i)
    (hQ : ∀ i ∈ s, 3 ≤ (q:ℝ)^(j i)) :
    ∑ i ∈ s, cost ((q:ℝ)^j i) ≤ 3 := by
  calc
    _ ≤ ∑ _i ∈ s, (3 : ℝ)/(d+2) := by
      apply sum_le_sum
      intro i hi
      have hle : (d:ℝ)+2 ≤ (q:ℝ)^(j i) := by
        exact_mod_cast hu.trans (Nat.pow_le_pow_right (by omega : 0 < q) (hj i hi).le)
      unfold cost
      have hl := hQ i hi
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      linarith
    _ ≤ 3 := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
      have hc : (s.card:ℝ) ≤ d := by exact_mod_cast hd
      linarith

theorem product_cost {s : Finset ι}
    (hQ : ∀ i ∈ s, 3 ≤ (q:ℝ)^(j i)) {u : ℕ} (hu : 0 < u)
    {C₀ : ℝ} (hs : ∑ i ∈ s, cost ((q:ℝ)^j i) ≤ C₀ + Real.log u) :
    (∏ i ∈ s, (1 + cost ((q:ℝ)^j i))) ≤ Real.exp C₀ * u := by
  have hp (i : ι) (hi : i ∈ s) : 0 < 1 + cost ((q:ℝ)^j i) :=
    add_pos_of_pos_of_nonneg zero_lt_one (cost_nonneg (hQ i hi))
  have hl : Real.log (∏ i ∈ s, (1 + cost ((q:ℝ)^j i))) ≤ C₀ + Real.log u := by
    rw [Real.log_prod (fun i hi => (hp i hi).ne')]
    refine le_trans (sum_le_sum (fun i hi => ?_)) hs
    simpa using Real.log_le_sub_one_of_pos (hp i hi)
  have he := (Real.log_le_iff_le_exp (prod_pos hp)).mp hl
  rwa [Real.exp_add,Real.exp_log (by positivity)] at he

theorem split_bound (hq : 2 ≤ q) {s : Finset ι}
    (hs : CountBound q j s) (hj : ∀ i ∈ s, 1 ≤ j i)
    (hQ : ∀ i ∈ s, 3 ≤ (q:ℝ)^(j i)) {d : ℕ} (hd : s.card ≤ d) :
    (∏ i ∈ s, (1 + cost ((q:ℝ)^j i))) ≤
      4 * Real.exp 16 * Real.log (d+2) := by
  let u := ⌈Real.logb q ((d:ℝ)+2)⌉₊
  have hqr : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq' : (1:ℝ) < q := by linarith
  have hd' : (1:ℝ) < (d:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hlog := Real.logb_pos hq' hd'
  have hu : 0 < u := Nat.ceil_pos.mpr hlog
  have hc : d+2 ≤ q^u := by
    have ht := (Real.logb_le_iff_le_rpow hq' (by linarith : 0 < (d:ℝ)+2)).mp
      (Nat.le_ceil (Real.logb (q:ℝ) ((d:ℝ)+2)))
    rw [Real.rpow_natCast] at ht
    change (d:ℝ)+2 ≤ (q:ℝ)^u at ht
    exact_mod_cast ht
  have hu' : (u:ℝ) ≤ 4 * Real.log (d+2) := by
    have he := Nat.ceil_lt_add_one hlog.le
    have hl := Real.log_two_gt_d9
    have hlq := Real.log_le_log (by norm_num) hqr
    have hld := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) d] : (2:ℝ) ≤ (d:ℝ)+2)
    have hle : Real.logb q ((d:ℝ)+2) ≤ 2 * Real.log (d+2) := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos hq')]
      nlinarith only [mul_nonneg (Real.log_pos hd').le (by linarith : 0 ≤ Real.log q - 1/2)]
    exact he.le.trans (by linarith)
  have hsmall := small_cost hq (u := u)
    (subset_count hs (filter_subset (fun i => j i ≤ u) s))
    (fun i hi => mem_Icc.mpr ⟨hj i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
    (fun i hi => hQ i (mem_filter.mp hi).1)
  have hlarge := large_cost hq ((card_filter_le s (fun i => ¬j i ≤ u)).trans hd)
    hc (fun _ hi => lt_of_not_ge (mem_filter.mp hi).2) (fun i hi => hQ i (mem_filter.mp hi).1)
  have htotal : ∑ i ∈ s, cost ((q:ℝ)^j i) ≤ 16 + Real.log u := by
    rw [← sum_filter_add_sum_filter_not s (fun i => j i ≤ u)]
    linarith
  refine (product_cost hQ hu htotal).trans ?_
  calc
    _ ≤ Real.exp 16 * (4 * Real.log (d+2)) :=
      mul_le_mul_of_nonneg_left hu' (Real.exp_pos _).le
    _ = _ := by ring

end Singular
end AffineShiftedStrip
