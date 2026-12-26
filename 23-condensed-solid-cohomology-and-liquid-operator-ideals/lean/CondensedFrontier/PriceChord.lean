import CondensedFrontier.PricePrimitive

noncomputable section

namespace CondensedFrontier.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

variable {I : Type} [DecidableEq I] {u : I → ℝ} {s : Finset I} {L r b : ℝ}

lemma Axis.gap_chord (h : Axis u s L) (hb : 0 < b) (hle : b ≤ r)
    {v e : ℝ} (hv : 0 ≤ v) (hv' : v ≤ b) (he : e = 1 ∨ e = -1) :
    (b-v)*(gap u s L r - (r+b)*b*v) ≤ b*gap u s L (r+e*v) := by
  have hm (a : ℝ) :
      (b-v)*min a r + v*min a (r+e*b) ≤ b*min a (r+e*v) := by
    rcases le_total a (r+e*v) with hh|hh
    · rw [min_eq_left hh]
      linarith only [mul_le_mul_of_nonneg_left (min_le_left a r) (sub_nonneg.mpr hv'),
        mul_le_mul_of_nonneg_left (min_le_left a (r+e*b)) hv]
    rw [min_eq_right hh]
    linarith only [mul_le_mul_of_nonneg_left (min_le_right a r) (sub_nonneg.mpr hv'),
      mul_le_mul_of_nonneg_left (min_le_right a (r+e*b)) hv]
  have hsum := sum_le_sum (s := s) fun i hi =>
    mul_le_mul_of_nonneg_left (hm (rad u s L i)) (h.fee_pos hi).le
  simp only [mul_add,mul_left_comm (fee u s L _),sum_add_distrib,← mul_sum] at hsum
  have hz : 0 ≤ r+e*b := by rcases he with rfl|rfl <;> linarith
  have ht := mul_nonneg hv (h.gap_nn hz)
  unfold gap at ht ⊢
  have hvb := sub_nonneg.mpr hv'
  rcases he with rfl|rfl
  · linarith only [ht,hsum,mul_nonneg (show 0 ≤ b*v*(b-v) by positivity)
       (show 0 ≤ 2*b-v by linarith)]
  linarith only [ht,hsum,show 0 ≤ b*v*(b-v)*(4*b+v) by positivity]

def primitive (r b c x : ℝ) :=
  72*(9/10)*r^2*((b*x-x^2/2)*c-(r+b)*b*(b*x^2/2-x^3/3))

lemma deriv_primitive (r b c x : ℝ) :
    HasDerivAt (primitive r b c)
      (72*(9/10)*r^2*((b-x)*(c-(r+b)*b*x))) x := by
  have hx := hasDerivAt_id' x
  have he := (((((hx.const_mul b).sub ((hx.pow 2).div_const 2)).mul_const c).sub
    (((((hx.pow 2).const_mul b).div_const 2).sub ((hx.pow 3).div_const 3)).const_mul ((r+b)*b)))).const_mul
      (72*(9/10)*r^2)
  convert he using 1
  · rfl
  ring

lemma Axis.gap_area (h : Axis u s L) (hb : 0 < b)
    (hr : 20*b ≤ r) (hr' : r+b ≤ 1) (hg : (r+b)*b^2 ≤ gap u s L r) :
    primitive r b (gap u s L r) b ≤ b*reserve u s L 1 := by
  let f := fun x => b*(reserve u s L (r+x)-reserve u s L (r-x)) -
    primitive r b (gap u s L r) x
  let g := fun x => b*(36*(r+x)^2*gap u s L (r+x)+36*(r-x)^2*gap u s L (r-x)) -
    72*(9/10)*r^2*((b-x)*(gap u s L r-(r+b)*b*x))
  have hd (x) (_ : x ∈ Set.Icc 0 b) : HasDerivAt f (g x) x := by
    have hx := hasDerivAt_id' x
    have he := ((((reserve_deriv u s L (r+x)).comp x (hx.const_add r)).sub
      ((reserve_deriv u s L (r-x)).comp x (hx.const_sub r))).const_mul b).sub
      (deriv_primitive r b (gap u s L r) x)
    convert he using 1
    · rfl
    unfold g
    ring
  have hn (x) (hx : x ∈ Set.Ioo 0 b) : 0 ≤ g x := by
    have h₀ := hx.1.le
    have h₁ := hx.2.le
    have ht : 0 ≤ r := by linarith
    have hle : b ≤ r := by linarith
    have hw : 0 ≤ gap u s L r-(r+b)*b*x := sub_nonneg.mpr (by
      linarith only [hg,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (r+b)*b by positivity)])
    have hy := h.gap_chord hb hle h₀ h₁ (.inl rfl)
    have hz := h.gap_chord hb hle h₀ h₁ (.inr rfl)
    rw [one_mul] at hy
    rw [neg_one_mul,← sub_eq_add_neg] at hz
    have hl : 9/10*r^2 ≤ (r-x)^2 := by
      linarith only [sq_nonneg r,pow_le_pow_left₀ (show 0 ≤ 19/20*r by positivity)
        (show 19/20*r ≤ r-x by linarith) 2]
    have hl' : 9/10*r^2 ≤ (r+x)^2 :=
      hl.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
    unfold g
    have hp := mul_nonneg (sub_nonneg.mpr h₁) hw
    linarith only [mul_le_mul hl hz hp (by positivity),mul_le_mul hl' hy hp (by positivity)]
  have ha := rise hb.le hd hn
  have hzero : primitive r b (gap u s L r) 0 = 0 := by unfold primitive; ring
  unfold f at ha
  rw [add_zero,sub_zero,hzero] at ha
  linarith only [ha,mul_nonneg hb.le (h.reserve_nn (show 0 ≤ r-b by linarith)),
    mul_le_mul_of_nonneg_left (h.reserve_mono (show 0 ≤ r+b by linarith) hr') hb.le]

lemma Axis.local_gap (h : Axis u s L) (hd : 1-load u s L s ≤ 21/100000)
    (hr : 65/100 ≤ r) (hr' : r ≤ 97/100) : r*gap u s L r ≤ 48/100000 := by
  let b := 1/(50*r)
  have hr₀ : 0 < r := by linarith
  have hb : 0 < b := by unfold b; positivity
  have he : b*r = 1/50 := by unfold b; field_simp
  have ht : 20*b ≤ r := by
    apply le_of_mul_le_mul_right _ hr₀
    linarith only [he,pow_le_pow_left₀ (by norm_num) hr 2]
  have ht' : r+b ≤ 1 := by
    apply le_of_mul_le_mul_right _ hr₀
    linarith only [he,hr',mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr')]
  have ha : (r+b)*b^2*r ≤ 21/50000 := by
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ b^2*r by positivity),
      congrArg (fun z => z^2) he]
  by_contra! hh
  have hg : (r+b)*b^2 ≤ gap u s L r := by
    apply le_of_mul_le_mul_right _ hr₀
    linarith only [ha,hh]
  have hw := h.gap_area hb ht ht' hg
  rw [h.reserve_one] at hw
  have hy : 36*(9/10)*(b*r)*(r*gap u s L r - (r+b)*b^2*r/3) ≤ 1-load u s L s := by
    apply le_of_mul_le_mul_left _ hb
    unfold primitive at hw
    linarith only [hw]
  rw [he] at hy
  linarith only [hy,ha,hd,hh]

end CondensedFrontier.Price
