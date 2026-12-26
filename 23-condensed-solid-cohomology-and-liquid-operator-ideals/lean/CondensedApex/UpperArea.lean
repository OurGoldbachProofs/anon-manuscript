import CondensedApex.UpperReserve

noncomputable section

namespace CondensedApex.Roll
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 4000

variable {I : Type} [DecidableEq I] {u : I → ℝ} {s p : Finset I} {L r b : ℝ}

/-- Both sides of a knot are integrated with their exact quadratic weights. -/
lemma symmetric_area (h : Axis u s L) (hb : 0 < b) (hr : b ≤ r) :
    36*(b*r)*(r*gap u s L r - (r+b)*b^2*r/3) ≤ reserve u s L (r+b)-reserve u s L (r-b) := by
  let f := fun x => b*(reserve u s L (r+x)-reserve u s L (r-x)) -
    (10/9)*primitive r b (gap u s L r) x
  let g := fun x => b*(36*(r+x)^2*gap u s L (r+x)+36*(r-x)^2*gap u s L (r-x)) -
    72*r^2*((b-x)*(gap u s L r-(r+b)*b*x))
  have hd (x) (_ : x ∈ Set.Icc 0 b) : HasDerivAt f (g x) x := by
    have hx := hasDerivAt_id' x
    have he := ((((reserve_deriv u s L (r+x)).comp x (hx.const_add r)).sub
      ((reserve_deriv u s L (r-x)).comp x (hx.const_sub r))).const_mul b).sub
      ((deriv_primitive r b (gap u s L r) x).const_mul (10/9))
    convert he using 1
    · rfl
    unfold g
    ring
  have hn (x) (hx : x ∈ Set.Ioo 0 b) : 0 ≤ g x := by
    have hy := h.gap_chord hb hr hx.1.le hx.2.le (.inl rfl)
    have hz := h.gap_chord hb hr hx.1.le hx.2.le (.inr rfl)
    rw [one_mul] at hy
    rw [neg_one_mul,← sub_eq_add_neg] at hz
    unfold g
    rcases le_total 0 ((b-x)*(gap u s L r-(r+b)*b*x)) with he|he
    · linarith only [mul_le_mul_of_nonneg_left hy (sq_nonneg (r+x)),
        mul_le_mul_of_nonneg_left hz (sq_nonneg (r-x)),mul_nonneg (sq_nonneg x) he]
    have h₁ := h.gap_nn (show 0 ≤ r+x by linarith [hx.1])
    have h₂ := h.gap_nn (show 0 ≤ r-x by linarith [hx.2])
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) he).trans
      (by positivity))
  have ha := rise hb.le hd hn
  apply le_of_mul_le_mul_left _ hb
  unfold f primitive at ha
  rw [add_zero,sub_zero] at ha
  linarith only [ha]

lemma local_arc (h : Axis u s L) (hd : 1-load u s L s ≤ 594/1000000)
    (hr : 45/100 ≤ r) (hr' : r ≤ 97/100) : r*gap u s L r ≤ 95/100000 := by
  let b := 24/1000/r
  have hr₀ : 0 < r := by linarith
  have hb : 0 < b := by unfold b; positivity
  have he : b*r = 24/1000 := by unfold b; field_simp
  have ht : 8*b ≤ r := by
    apply le_of_mul_le_mul_right _ hr₀
    linarith only [he,pow_le_pow_left₀ (by norm_num) hr 2]
  have ht' : r+b ≤ 1 := by
    apply le_of_mul_le_mul_right _ hr₀
    linarith only [he,hr',mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr')]
  have ha : (r+b)*b^2*r ≤ 648/1000000 := by
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ b^2*r by positivity),
      congrArg (fun z => z^2) he]
  have hw := symmetric_area (r := r) h hb (by linarith)
  have hh := h.reserve_mono (show 0 ≤ r+b by linarith) ht'
  rw [h.reserve_one] at hh
  rw [he] at hw
  linarith only [hw,hh,ha,hd,h.reserve_nn (show 0 ≤ r-b by linarith)]

def tax (e : ℝ) := 632/1000000 + 636/100*e

lemma weighted_arc (h : Axis u s L) (hr : 8/10 ≤ r) (hr' : r ≤ 9795/10000) :
    (1+r+r^2)*3/2*gap u s L r ≤ tax (1-load u s L s-reserve u s L (3/4)) := by
  let b := 20/1000/r
  have hr₀ : 0 < r := by linarith
  have hb : 0 < b := by unfold b; positivity
  have he : b*r = 20/1000 := by unfold b; field_simp
  have ht : 32*b ≤ r := by
    apply le_of_mul_le_mul_right _ hr₀
    linarith only [he,pow_le_pow_left₀ (by norm_num) hr 2]
  have ht' : r+b ≤ 1 := by
    apply le_of_mul_le_mul_right _ hr₀
    linarith only [he,hr',mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr')]
  have ha : (r+b)*b^2*r ≤ 413/1000000 := by
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ b^2*r by positivity),
      congrArg (fun z => z^2) he]
  have hw := symmetric_area (r := r) h hb (by linarith)
  have hh := h.reserve_mono (show 0 ≤ r+b by linarith) ht'
  have hl := h.reserve_mono (show (0:ℝ) ≤ 3/4 by norm_num)
    (show 3/4 ≤ r-b by linarith)
  rw [h.reserve_one] at hh
  rw [he] at hw
  have hg := h.gap_nn hr₀.le
  unfold tax
  linarith only [hw,hh,hl,ha,mul_nonneg (mul_nonneg (sub_nonneg.mpr hr)
    (sub_nonneg.mpr hr')) hg,mul_le_mul_of_nonneg_right hr hg,hg]

end CondensedApex.Roll
