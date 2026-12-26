import CondensedFrontier.PriceAverage

noncomputable section

namespace CondensedFrontier.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

variable {I : Type} [DecidableEq I] {u : I → ℝ} {s : Finset I} {L r : ℝ}

lemma Axis.tail_size (h : Axis u s L) (hr : 0 ≤ r) :
    height u s (small u s L r) ≤ 1155/1000*r^3+33/2*gap u s L r := by
  have hp := h.gap_nn (show 0 ≤ 11/10*r by positivity)
  rw [h.gap_eq r]
  rw [gap,← sum_filter_add_sum_filter_not s (fun i => r < rad u s L i)] at hp
  simp only [not_lt] at hp
  have hl : (∑ i ∈ large u s L r, fee u s L i * min (rad u s L i) (11/10*r)) ≤
      11/10*r*cost u s L (large u s L r) := by
    rw [← sum_fee,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (min_le_right ..) (h.fee_pos (mem_filter.mp hi).1).le
  have hs : (∑ i ∈ small u s L r, fee u s L i * min (rad u s L i) (11/10*r)) =
      2/3 * height u s (small u s L r) := by
    rw [← sum_wid,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [min_eq_left ((mem_filter.mp hi).2.trans (show r ≤ 11/10*r by linarith))]
    linarith only [h.link (mem_filter.mp hi).1]
  unfold large at hl ⊢
  unfold small at hs ⊢
  linarith only [hp,hl,hs]

lemma Axis.mean_lower (h : Axis u s L) (hd : 1-load u s L s ≤ 21/100000) :
    9*(3/4:ℝ)^4*(624/1000) ≤ spanFee u s L (3/4) := by
  have hm := h.reserve_mono (a := 3/4) (b := 1) (by norm_num) (by norm_num)
  rw [h.reserve_one] at hm
  rw [h.span_eq]
  linarith only [hm,hd,h.gap_nn (show (0:ℝ) ≤ 3/4 by norm_num)]

lemma Axis.transport (h : Axis u s L) (E : ℝ) (he : 0 ≤ E)
    (hb : ∀ t : ℝ, 0 < t → reserve u s L t ≤ 180/13*t^3*gap u s L t+E*t^6)
    (hd : 1-load u s L s+13/17*E ≤ 422/1000000)
    (hr : 0 < r) (hr' : r ≤ 1) :
    (reserve u s L r)^5 ≤ (422/1000000)^5 * r^13 := by
  let A := fun t => reserve u s L t + 13/17*E*t^6
  let B := fun t => 36*t^2*gap u s L t + 13/17*E*6*t^5
  let f := fun t => A t ^ 5 / t ^ 13
  let g := fun t => (A t ^ 4 * t ^ 12 * (5*t*B t - 13*A t)) / (t^13)^2
  have hd' (t : ℝ) (ht : t ∈ Set.Icc r 1) : HasDerivAt f (g t) t := by
    have ht' := hr.trans_le ht.1
    have hx := hasDerivAt_id' t
    have hw : HasDerivAt A (B t) t := by
      convert (reserve_deriv u s L t).add (((hx.pow 6).const_mul (13/17*E))) using 1
      unfold B
      ring
    convert (hw.pow 5).div (hx.pow 13) (by dsimp; positivity) using 1
    simp only [g,Pi.pow_apply]
    ring
  have hn (t : ℝ) (ht : t ∈ Set.Ioo r 1) : 0 ≤ g t := by
    have ht' := hr.trans ht.1
    have he' : 0 ≤ 5*t*B t - 13*A t := by
      unfold A B
      linarith only [hb t ht']
    unfold g
    positivity
  have hh := rise hr' hd' hn
  have ha : 0 ≤ reserve u s L r := h.reserve_nn hr.le
  have hle : reserve u s L r ≤ A r := le_add_of_nonneg_right (by positivity)
  have ha' : A 1 ≤ 422/1000000 := by
    simpa only [A,h.reserve_one,one_pow,mul_one] using hd
  unfold f at hh
  rw [one_pow,div_one,div_le_iff₀ (by positivity)] at hh
  exact (pow_le_pow_left₀ ha hle _).trans (hh.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by unfold A; have := h.reserve_nn zero_le_one; positivity) ha' _) (by positivity)))

lemma Axis.vote_floor (h : Axis u s L) {v v₀ H t : ℝ}
    (hv₀ : 0 < v₀) (hv : v₀ ≤ v) (ht : 0 < t)
    (hg : ∀ z : ℝ, 0 < z → z < t → v*z*(cost u s L (large u s L z)-1+H) ≤ gap u s L z) :
    v₀*(9*H-6*t^2)*t^4 ≤ (1+3*v₀)*reserve u s L t := by
  have hm := h.mean_cut (A := v*(1-H)) (B := 1) (C := v) ht.le
    (fun z hz ht' => by linarith only [hg z hz ht'])
  rw [h.span_eq] at hm
  have hs : 0 ≤ 36*v*t^3*gap u s L t := by
    have := hv₀.trans_le hv
    have := h.gap_nn ht.le
    positivity
  apply le_of_mul_le_mul_left _ (hv₀.trans_le hv)
  have hn := mul_le_mul_of_nonneg_right hv (h.reserve_nn ht.le)
  linarith only [mul_le_mul_of_nonneg_left hm hv₀.le,hn,mul_nonneg hv₀.le hs]

end CondensedFrontier.Price
