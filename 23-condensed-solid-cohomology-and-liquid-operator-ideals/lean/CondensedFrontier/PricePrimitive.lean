import CondensedFrontier.PriceProfile

noncomputable section

namespace CondensedFrontier.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

open Filter Topology

variable {I : Type} {u : I → ℝ} {s : Finset I} {L r : ℝ}

def piece (a r : ℝ) := if r ≤ a then 9*r^4 else 12*r^3*a - 3*a^4

lemma piece_right {a x : ℝ} (h : a ≤ x) : piece a x = 12*x^3*a - 3*a^4 := by
  unfold piece
  split
  · have : a = x := by linarith
    rw [this]
    ring
  rfl

lemma piece_deriv (a x : ℝ) : HasDerivAt (piece a) (36*x^2*min a x) x := by
  have h₁ : HasDerivAt (fun z : ℝ => 9*z^4) (36*x^2*x) x := by
    convert ((hasDerivAt_id' x).pow 4).const_mul 9 using 1
    ring
  have h₂ : HasDerivAt (fun z : ℝ => 12*z^3*a - 3*a^4) (36*x^2*a) x := by
    convert ((((hasDerivAt_id' x).pow 3).const_mul 12).mul_const a).sub_const (3*a^4) using 1
    ring
  rcases lt_trichotomy x a with h|rfl|h
  · rw [min_eq_right h.le]
    apply h₁.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    exact ite_eq_left hy.le
  · rw [min_self,← hasDerivWithinAt_univ,← Set.Iic_union_Ici (a := x)]
    apply HasDerivWithinAt.union
    · exact h₁.hasDerivWithinAt.congr (fun y hy => ite_eq_left hy) (ite_eq_left le_rfl)
    exact h₂.hasDerivWithinAt.congr (fun y hy => piece_right hy) (piece_right le_rfl)
  rw [min_eq_left h.le]
  apply h₂.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with y hy
  exact piece_right hy.le

def gap (u : I → ℝ) (s : Finset I) (L r : ℝ) :=
  (∑ i ∈ s, fee u s L i * min (rad u s L i) r) + r^3/3-r

def reserve (u : I → ℝ) (s : Finset I) (L r : ℝ) :=
  (∑ i ∈ s, fee u s L i * piece (rad u s L i) r) + 2*r^6-9*r^4

lemma reserve_deriv (u : I → ℝ) (s : Finset I) (L r : ℝ) :
    HasDerivAt (reserve u s L) (36*r^2*gap u s L r) r := by
  have ht := HasDerivAt.sum (u := s) fun i _ =>
    (piece_deriv (rad u s L i) r).const_mul (fee u s L i)
  have hp := (ht.add (((hasDerivAt_id' r).pow 6).const_mul 2)).sub
    (((hasDerivAt_id' r).pow 4).const_mul 9)
  convert hp using 1
  · ext y
    simp [reserve]
  unfold gap
  simp only [mul_sub,mul_add,mul_sum]
  rw [sum_congr (s₁ := s) (s₂ := s) rfl
    (fun i _ => mul_left_comm (36*r^2) (fee u s L i) (min (rad u s L i) r))]
  ring

lemma reserve_zero (u : I → ℝ) (s : Finset I) (L : ℝ) (hr : ∀ i ∈ s, 0 < rad u s L i) :
    reserve u s L 0 = 0 := by
  simp only [reserve]
  rw [sum_eq_zero (fun i hi => show fee u s L i * piece (rad u s L i) 0 = 0 by
    simp [piece,(hr i hi).le])]
  norm_num

lemma gap_zero (u : I → ℝ) (s : Finset I) (L : ℝ) (hr : ∀ i ∈ s, 0 < rad u s L i) :
    gap u s L 0 = 0 := by
  simp only [gap]
  rw [sum_eq_zero (fun i hi => show fee u s L i * min (rad u s L i) 0 = 0 by
    simp [min_eq_right (hr i hi).le])]
  norm_num

lemma rise {f g : ℝ → ℝ} {a b : ℝ} (h : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (g x) x)
    (hn : ∀ x ∈ Set.Ioo a b, 0 ≤ g x) : f a ≤ f b := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) _ _ (Set.left_mem_Icc.mpr h)
    (Set.right_mem_Icc.mpr h) h
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    exact hn x (by simpa only [interior_Icc] using hx)

variable [DecidableEq I]

lemma Axis.gap_eq (h : Axis u s L) (r : ℝ) :
    gap u s L r = cost u s L (large u s L r)*r +
      2/3*height u s (small u s L r) + r^3/3-r := by
  rw [gap,← sum_filter_add_sum_filter_not s (fun i => r < rad u s L i),
    ← sum_fee,← sum_wid,sum_mul,mul_sum]
  simp only [large,small,not_lt]
  congr 3
  · exact sum_congr rfl fun i hi => by rw [min_eq_right (mem_filter.mp hi).2.le]
  · refine sum_congr rfl fun i hi => ?_
    rw [min_eq_left (mem_filter.mp hi).2]
    linarith only [h.link (mem_filter.mp hi).1]

lemma Axis.reserve_eq (h : Axis u s L) (r : ℝ) :
    reserve u s L r = 9*r^3*gap u s L r + 2*r^3*height u s (small u s L r) -
      load u s L (small u s L r) - r^6 := by
  rw [reserve,← sum_filter_add_sum_filter_not s (fun i => r < rad u s L i)]
  simp only [not_lt]
  rw [h.gap_eq,← sum_fee,← sum_wid,← h.load_sum (small_sub r)]
  have hp (i : I) (hi : i ∈ large u s L r) :
      fee u s L i * piece (rad u s L i) r = fee u s L i * (9*r^4) := by
    simp [piece,(mem_filter.mp hi).2.le]
  have hs (i : I) (hi : i ∈ small u s L r) :
      fee u s L i * piece (rad u s L i) r =
        8*r^3*wid u s i - 2*wid u s i*rad u s L i^3 := by
    rw [piece_right (mem_filter.mp hi).2]
    have ht := h.link (mem_filter.mp hi).1
    linarith only [congrArg (fun z => z*r^3) ht,congrArg (fun z => z*rad u s L i^3) ht]
  unfold large at hp ⊢
  unfold small at hs ⊢
  rw [sum_congr rfl hp,sum_congr rfl hs,sum_sub_distrib,← sum_mul,← mul_sum]
  ring

lemma Axis.gap_nn (h : Axis u s L) (hr : 0 ≤ r) : 0 ≤ gap u s L r := by
  have hp := h.price (large u s L r) (large_sub r)
  rw [rem_large] at hp
  rw [h.gap_eq]
  linarith only [mul_le_mul_of_nonneg_right hp hr,
    potential_tangent hr (height_nn u s (small u s L r))]

lemma Axis.reserve_mono (h : Axis u s L) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    reserve u s L a ≤ reserve u s L b := by
  apply rise hab (fun x _ => reserve_deriv u s L x)
  exact fun _ hx => mul_nonneg (by positivity) (h.gap_nn (ha.trans hx.1.le))

lemma Axis.reserve_nn (h : Axis u s L) (hr : 0 ≤ r) : 0 ≤ reserve u s L r :=
  (reserve_zero u s L (fun _ hi => h.rad_pos hi)).symm.le.trans (h.reserve_mono le_rfl hr)

lemma Axis.reserve_one (h : Axis u s L) :
    reserve u s L 1 = 1-load u s L s := by
  have hs : small u s L 1 = s := filter_true_of_mem fun _ hi => h.rad_le hi
  have hl : large u s L 1 = ∅ := filter_false_of_mem fun _ hi => (h.rad_le hi).not_gt
  rw [h.reserve_eq,h.gap_eq,hs,hl,height,div_self h.length.ne',cost,pay,sum_empty,zero_div]
  ring

end CondensedFrontier.Price
