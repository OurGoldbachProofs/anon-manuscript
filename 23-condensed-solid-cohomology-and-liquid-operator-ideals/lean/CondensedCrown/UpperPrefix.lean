import CondensedCrown.UpperScale

/-! The secant argument with a nonempty remainder. At the end of the prefix
one keeps the last multiplier times the unused part of the cut inequality. -/
noncomputable section
namespace CondensedCrown.Cut
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price
open CondensedZenith.Cost (deficit)

set_option maxRecDepth 5000

lemma jump {P Q x a f : ℝ} (z : ℝ) (hp : 0 < x) (hq : 0 ≤ Q) (ha : 0 ≤ a)
    (he : P - Q = x) (hf : 3*f*a = 2*x) :
    2*x*a^3 + 4/9*z*x^2 + 9*a^4*(f-potential P+potential Q) ≤
      (1+2/9*z^2)*(P^2-Q^2) := by
  let D := potential P-potential Q
  let R := (1+2/9*z^2)*(P^2-Q^2)-4/9*z*x^2
  have h : Q < P := sub_pos.mp (he.symm ▸ hp)
  have hd : 0 ≤ D := sub_nonneg.mpr (potential_mono hq h.le)
  have hk : 16*x^4 ≤ 27*D^3*R := by
    have hw := supported_remainder (hq.trans_lt h) hq h.le z
    rw [he] at hw
    unfold D R
    linarith only [hw]
  have hr : 0 < R := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hk) (by positivity)
  have hl : (2*a^3*x)^4 ≤ (3*a^4*D)^3*R := by
    linarith only [mul_le_mul_of_nonneg_right hk (show 0 ≤ a^12 by positivity)]
  have hu := quartic (by positivity) hr.le (by positivity) hl
  unfold D R at hu
  linarith only [hu,congrArg (fun z => z*a^3) hf]

variable {I : Type} [DecidableEq I] {u : I → ℝ} {s p : Finset I} {L r : ℝ}

theorem prefix_bound (h : Axis u s L) (z : ℝ) (hp : p ⊆ s) (hr : 0 ≤ r)
    (hh : ∀ i ∈ p, r ≤ rad u s L i) :
    load u s L p + 4/9*z*(mass u p/(total u s)^2) +
      9*r^4*(cost u s L p-1+potential (height u s (s \ p))) ≤
      (1+2/9*z^2)*(1-height u s (s \ p)^2) := by
  induction p using Finset.induction_on_min_value (rad u s L) generalizing r with
  | empty =>
    have hone : potential 1 = 1 := by
      apply (pow_left_inj₀ (potential_nn _) zero_le_one (by decide : 3 ≠ 0)).mp
      rw [potential_cube zero_le_one,one_pow,one_pow]
    simp [height,h.length.ne',hone,load,cost,mass,pay]
  | insert i p hi hmin ih =>
    have hi' := hp (mem_insert_self i p)
    have hp' : p ⊆ s := (subset_insert i p).trans hp
    have hx : 0 < wid u s i := div_pos (Real.sqrt_pos.mpr
      (positive_of_bad h.nn h.rate h.expensive i hi')) h.length
    have he : height u s (s \ p)-height u s (s \ insert i p) = wid u s i := by
      rw [sdiff_insert,← sum_wid,← sum_wid,sub_eq_iff_eq_add]
      exact (add_sum_erase _ _ (mem_sdiff.mpr ⟨hi',hi⟩)).symm
    have ht := jump z hx (height_nn ..) (h.rad_pos hi').le he (h.link hi')
    have hk := ih hp' (h.rad_pos hi').le hmin
    have hs : mass u (insert i p)/(total u s)^2 =
        wid u s i^2 + mass u p/(total u s)^2 := by
      rw [wid,div_pow,Real.sq_sqrt (h.nn i),mass,mass,sum_insert hi,add_div]
    have hm : load u s L (insert i p) = 2*wid u s i*rad u s L i^3 + load u s L p := by
      rw [← h.load_sum hp,← h.load_sum hp',sum_insert hi]
    have hb : cost u s L (insert i p) = fee u s L i + cost u s L p := by
      rw [← sum_fee,← sum_fee,sum_insert hi]
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (hh _ (mem_insert_self ..)) 4)
        (show (0:ℝ) ≤ 9 by norm_num)) (by linarith only [h.price _ hp]))) ?_
    rw [hs,hm,hb]
    linarith only [hk,ht]

lemma prefix_spent (h : Axis u s L) (z : ℝ) (hr : 4/5 ≤ r) :
    let T := height u s (small u s L r)
    let Z := mass u (large u s L r)/(total u s)^2
    4/9*z*Z - 2/9*z^2*(1-T^2) +
      (T^2-8*r^3*T-2*r^6+9*r^4*potential T) ≤ spent u s L := by
  have hr' : 0 ≤ r := by linarith
  have hp := prefix_bound h z (large_sub r) hr' (fun i hi => (mem_filter.mp hi).2.le)
  rw [rem_large] at hp
  have hh := h.reserve_mono (show (0:ℝ) ≤ 4/5 by norm_num) hr
  have he : load u s L (small u s L r) + load u s L (large u s L r) = load u s L s := by
    rw [← h.load_sum (small_sub _),← h.load_sum (large_sub _),
      ← h.load_sum (Subset.refl _),← rem_large,sum_sdiff (large_sub _)]
  have hm := h.reserve_eq r
  rw [h.gap_eq] at hm
  dsimp only
  unfold spent fund deficit
  linarith only [hp,hh,he,hm]

end CondensedCrown.Cut
