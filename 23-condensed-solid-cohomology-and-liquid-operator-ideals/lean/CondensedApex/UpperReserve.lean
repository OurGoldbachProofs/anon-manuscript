import CondensedApex.UpperTwoScales

noncomputable section

namespace CondensedApex.Roll
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 4000

variable {I : Type} [DecidableEq I] {u : I → ℝ} {s : Finset I} {L r : ℝ}

def bound (b d : ℝ) := 188/100*b + 221/100*d

lemma two_stage (h : Axis u s L) {b : ℝ} (hb : 0 ≤ b)
    (hB : ∀ z, 0 < z →
      reserve u s L z ≤ 180/13*z^3*gap u s L z + premium b (1-load u s L s)*z^6 ∧
      reserve u s L z ≤ 90/7*z^3*gap u s L z + extra b (1-load u s L s)*z^6)
    (hr : 0 < r) (hr' : r ≤ 1/2) :
    (reserve u s L r+5/7*premium b (1-load u s L s)*r^6)^5 ≤
      (bound b (1-load u s L s))^5*r^14 := by
  let d := 1-load u s L s
  have hd : 0 ≤ d := by simpa only [h.reserve_one] using h.reserve_nn zero_le_one
  have hp : 0 ≤ premium b d := by unfold premium; positivity
  have hq : 0 ≤ extra b d := by unfold extra; positivity
  have ha : 0 ≤ bound b d := by unfold bound; positivity
  have htop := Scale.transport_debit h hp le_rfl (fun z hz => (hB z hz).1)
      (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  have hmid : reserve u s L (1/2)+5/7*premium b d*(1/2)^6 ≤
      (d+13/17*premium b d)*(165/1000) := by
    apply (Odd.strictMono_pow (by decide : Odd 5)).le_iff_le.mp
    rw [mul_pow (d+_)]
    exact htop.trans (mul_le_mul_of_nonneg_left (by norm_num)
      (pow_nonneg (show 0 ≤ d+13/17*premium b d by positivity) 5))
  let F := fun z => reserve u s L z+7/8*extra b d*z^6
  let g := fun z => 36*z^2*gap u s L z+7/8*extra b d*(6*z^5)
  have hF (z) : HasDerivAt F (g z) z := by
    convert (reserve_deriv u s L z).add (((hasDerivAt_id' z).pow 6).const_mul (7/8*extra b d)) using 1
    unfold g
    ring
  have hw (z) (hz : z ∈ Set.Icc r (1/2)) := ((hF z).pow 5).div ((hasDerivAt_id' z).pow 14)
    (show ((fun x : ℝ => x)^14) z ≠ 0 from pow_ne_zero _ (hr.trans_le hz.1).ne')
  have ht := rise hr' hw (fun z hz => by
    have hz' := hr.trans hz.1
    have hs : 0 ≤ 5*z*g z-14*F z := by
      unfold F g d
      linarith only [(hB z hz').2]
    apply div_nonneg _ (sq_nonneg _)
    simp only [Pi.pow_apply]
    norm_num
    linarith only [mul_nonneg hs (show 0 ≤ F z^4*z^13 by positivity)])
  simp only [Pi.div_apply,Pi.pow_apply] at ht
  have hsub : reserve u s L r+5/7*premium b d*r^6 ≤ F r := by
    unfold F premium extra
    linarith only [show 0 ≤ b*r^6 by positivity,show 0 ≤ d*r^6 by positivity]
  have he : F (1/2) ≤ bound b d*(1435/10000) := by
    unfold F bound extra
    unfold premium at hmid
    linarith only [hb,hd,hmid]
  have h₁ : F (1/2)^5/(1/2)^14 ≤ bound b d^5 := by
    rw [div_le_iff₀ (by norm_num)]
    refine ((Odd.strictMono_pow (by decide : Odd 5)).monotone he).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by norm_num) (pow_nonneg ha 5)
  exact ((Odd.strictMono_pow (by decide : Odd 5)).monotone hsub).trans
    ((div_le_iff₀ (by positivity)).mp (ht.trans h₁))

lemma finish (h : Axis u s L) {b V G t : ℝ} (hb : 0 ≤ b)
    (hv : 0 < V) (hv' : V ≤ 1/10) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hB : ∀ z, 0 < z →
      reserve u s L z ≤ 180/13*z^3*gap u s L z + premium b (1-load u s L s)*z^6 ∧
      reserve u s L z ≤ 90/7*z^3*gap u s L z + extra b (1-load u s L s)*z^6)
    (hF : ∀ z, 0 < z → z < t → reserve u s L z ≤
      180/13*z^3*gap u s L z + premium b (1-load u s L s)*z^6 -
      24/5*z^4*(V*(cost u s L (large u s L z)-1)+G))
    (htest : (bound b (1-load u s L s))^5 < (12*(2/3*G-2/7*V*t^2))^5*t^6) : False := by
  have hl := Scale.forced_lower h (H := G/V) (E := premium b (1-load u s L s))
    hv.le hv' ht (fun z hz hz' => by rw [mul_add V,mul_div_cancel₀ _ hv.ne']; exact hF z hz hz')
  have he : 12*V*t^4*(2/3*(G/V)-2/7*t^2) = 12*(2/3*G-2/7*V*t^2)*t^4 := by field_simp
  rw [he] at hl
  have hs := ((Odd.strictMono_pow (by decide : Odd 5)).monotone hl).trans (two_stage h hb hB ht ht')
  linarith only [hs,mul_lt_mul_of_pos_right htest (pow_pos ht 14)]

end CondensedApex.Roll
