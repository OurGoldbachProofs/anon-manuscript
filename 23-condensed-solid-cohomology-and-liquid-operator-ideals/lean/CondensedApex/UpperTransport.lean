import CondensedApex.UpperFlux

noncomputable section

namespace CondensedApex.Scale
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 4000

variable {I : Type} [DecidableEq I] {u : I → ℝ} {s : Finset I} {L r : ℝ}

/-- The allowance added in the upper estimate pays the entire lower boundary term. -/
lemma transport_debit (h : Axis u s L) {E cap : ℝ} (he : 0 ≤ E)
    (hd : 1-load u s L s + 13/17*E ≤ cap)
    (hB : ∀ z, 0 < z → reserve u s L z ≤ 180/13*z^3*gap u s L z+E*z^6)
    (hr : 0 < r) (hr' : r ≤ 1) :
    (reserve u s L r+5/7*E*r^6)^5 ≤ cap^5*r^13 := by
  let F := fun z => reserve u s L z+13/17*E*z^6
  let g := fun z => 36*z^2*gap u s L z+13/17*E*(6*z^5)
  have hF (z) : HasDerivAt F (g z) z := by
    convert (reserve_deriv u s L z).add (((hasDerivAt_id' z).pow 6).const_mul (13/17*E)) using 1
    unfold g
    ring
  have hw (z) (hz : z ∈ Set.Icc r 1) := ((hF z).pow 5).div ((hasDerivAt_id' z).pow 13)
    (show ((fun x : ℝ => x)^13) z ≠ 0 from pow_ne_zero _ (hr.trans_le hz.1).ne')
  have ht := rise hr' hw (fun z hz => by
    have hz' := hr.trans hz.1
    have hs : 0 ≤ 5*z*g z-13*F z := by
      unfold F g
      linarith only [hB z hz']
    apply div_nonneg _ (sq_nonneg _)
    simp only [Pi.pow_apply]
    norm_num
    linarith only [mul_nonneg hs (show 0 ≤ F z^4*z^12 by positivity)])
  simp only [Pi.div_apply,Pi.pow_apply,one_pow,div_one] at ht
  rw [div_le_iff₀ (pow_pos hr 13)] at ht
  have h₁ : F 1 ≤ cap := by simpa only [F,one_pow,mul_one,h.reserve_one] using hd
  have h₂ : reserve u s L r+5/7*E*r^6 ≤ F r := by
    unfold F
    linarith only [show 0 ≤ E*r^6 by positivity]
  have ha := h.reserve_nn hr.le
  have hb := h.reserve_nn zero_le_one
  exact (pow_le_pow_left₀ (by positivity) h₂ _).trans (ht.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by unfold F; positivity) h₁ _) (by positivity)))

end CondensedApex.Scale
