import CondensedApex.UpperSavings

noncomputable section
namespace CondensedApex.Roll
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 5000

variable {r s t R F h z U X W x y w a b c L P Q : ℝ}

def Vote (a b c x y w W P Q : ℝ) := ∃ d e f g : ℝ,
  root (W+|x-d*a|+|y-d*b|+|w-d*c|)+root (W+|x+e*a|+|y-e*b|+|w-e*c|)+
  root (W+|x-f*a|+|y+f*b|+|w-f*c|)+root (W+|x-g*a|+|y-g*b|+|w+g*c|) +
    P*(|d|+|e|+|f|+|g|) ≤ Q

lemma Vote.swap (H : Vote a b c x y w W P Q) : Vote b a c y x w W P Q := by
  obtain ⟨d,e,f,g,h⟩ := H
  refine ⟨d,f,e,g,?_⟩
  simp only [add_comm,add_left_comm,add_assoc] at h ⊢
  exact h

lemma Vote.turn (H : Vote a b c x y w W P Q) : Vote a c b x w y W P Q := by
  obtain ⟨d,e,f,g,h⟩ := H
  refine ⟨d,e,g,f,?_⟩
  simp only [add_comm,add_left_comm,add_assoc] at h ⊢
  exact h

lemma Vote.flip (H : Vote a b c x y w W P Q) : Vote a b c (-x) y w W P Q := by
  obtain ⟨d,e,f,g,h⟩ := H
  refine ⟨e,d,-g,-f,?_⟩
  simp only [neg_mul,abs_neg,sub_neg_eq_add,← sub_eq_add_neg,
    show ∀ v : ℝ, -x-v = -(x+v) by intro; ring,
    show ∀ v : ℝ, -x+v = -(x-v) by intro; ring] 
  linarith only [h]

lemma Vote.abs (H : Vote a b c |x| y w W P Q) : Vote a b c x y w W P Q := by
  rcases le_total 0 x with hx|hx
  · rwa [abs_of_nonneg hx] at H
  rw [abs_of_nonpos hx] at H
  simpa only [neg_neg] using H.flip

lemma Triple.ordered (H : Triple r s t R F) (hu : 0 < U) (hz : R ≤ z)
    (hw : 0 ≤ W) (hx : a+b+c = U*z) (he : W+(a+b+c) = U)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ha' : a ≤ b+c) (hc' : c ≤ a+b)
    (hx' : x ≤ 1) (hy : y ≤ x) (hz' : w ≤ y) (hw' : 0 ≤ w)
    (hl : 0 ≤ L) (hl' : 49/100 < h → (slope3 s-slope3 t)/4*z ≤ L) :
    Vote a b c (x*a) (y*b) (w*c) W (root U*L) (payout r s t R z h U L) := by
  have hx₀ := hw'.trans (hz'.trans hy)
  have hy₀ := hw'.trans hz'
  have hy' := hy.trans hx'
  have hw₁ := hz'.trans hy'
  rcases le_or_gt h (3/4) with hh|hh
  · refine ⟨y,w,w,y,?_⟩
    simp only [sub_self,abs_zero,abs_of_nonneg hy₀,abs_of_nonneg hw',
      abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hy ha)),
      abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hz'.trans hy) ha)),
      abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hz' hb)),
      abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_right hz' hc)),
      abs_of_nonneg (add_nonneg (mul_nonneg hx₀ ha) (mul_nonneg hw' ha)),
      abs_of_nonneg (add_nonneg (mul_nonneg hy₀ hb) (mul_nonneg hw' hb)),
      abs_of_nonneg (add_nonneg (mul_nonneg hw' hc) (mul_nonneg hy₀ hc))]
    refine H.regular hu hz hx ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl hl' hh
    · linarith only [hw,mul_le_mul_of_nonneg_right hy ha,mul_le_mul_of_nonneg_right hz' hc]
    · linarith only [hw,mul_le_mul_of_nonneg_right hz' hb,mul_nonneg hx₀ ha,mul_nonneg hw' ha]
    · linarith only [hw,mul_le_mul_of_nonneg_right (hz'.trans hy) ha,
        mul_nonneg hy₀ hb,mul_nonneg hw' hb]
    · linarith only [hw,mul_le_mul_of_nonneg_right hy ha,mul_nonneg hw' hc,mul_nonneg hy₀ hc]
    · linarith only [hx',hy,hz']
    · linarith only [he,mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hy),
        mul_le_mul_of_nonneg_right hx' ha,mul_le_mul_of_nonneg_right hx' hb,
        mul_le_mul_of_nonneg_right hx' hc]
    · linarith only [he,mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr hy),
        mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr hz'),
        mul_le_mul_of_nonneg_right hx' (show 0 ≤ a+b+c by positivity),
        mul_le_mul_of_nonneg_right hy' (show 0 ≤ a+b+c by positivity)]
  refine ⟨1,0,0,0,?_⟩
  simp only [one_mul,zero_mul,abs_zero,abs_one,add_zero,sub_zero,
    abs_of_nonpos (sub_nonpos.mpr (mul_le_of_le_one_left ha hx')),
    abs_of_nonpos (sub_nonpos.mpr (mul_le_of_le_one_left hb hy')),
    abs_of_nonpos (sub_nonpos.mpr (mul_le_of_le_one_left hc hw₁)),
    abs_of_nonneg (mul_nonneg hx₀ ha),abs_of_nonneg (mul_nonneg hy₀ hb),
    abs_of_nonneg (mul_nonneg hw' hc)]
  refine H.rare hu hz hx ?_ (by positivity) ?_ ?_ hh
  · linarith only [hw,mul_le_of_le_one_left ha hx',mul_le_of_le_one_left hb hy',
      mul_le_of_le_one_left hc hw₁]
  · linarith only [he]
  linarith only [he,mul_le_of_le_one_left ha hx',mul_le_of_le_one_left hb hy',
    mul_le_of_le_one_left hc hw₁]

lemma Triple.sorted (H : Triple r s t R F) (hu : 0 < U) (hz : R ≤ z)
    (hw : 0 ≤ W) (hx : a+b+c = U*z) (he : W+(a+b+c) = U)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha' : a ≤ b+c) (hb' : b ≤ a+c) (hc' : c ≤ a+b)
    (hx' : x ≤ 1) (hy : y ≤ x) (hy' : 0 ≤ y) (hw' : 0 ≤ w) (hw₁ : w ≤ 1)
    (hl : 0 ≤ L) (hl' : 49/100 < h → (slope3 s-slope3 t)/4*z ≤ L) :
    Vote a b c (x*a) (y*b) (w*c) W (root U*L) (payout r s t R z h U L) := by
  rcases le_total w y with hw₂|hw₂
  · exact H.ordered hu hz hw hx he ha hb hc ha' hc' hx' hy hw₂ hw' hl hl'
  rcases le_total w x with hw₃|hw₃
  · exact (H.ordered hu hz hw (by linarith only [hx]) (by linarith only [he])
      ha hc hb (by linarith only [ha']) hb' hx' hw₃ hw₂ hy' hl hl').turn
  exact (H.ordered hu hz hw (by linarith only [hx]) (by linarith only [he])
    hc ha hb hc' (by linarith only [hb']) hw₁ hw₃ hy hy' hl hl').swap.turn

lemma Triple.vote (H : Triple r s t R F) (hu : 0 < U) (hz : R ≤ z)
    (hw : 0 ≤ W) (hx : a+b+c = U*z) (he : W+(a+b+c) = U)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha' : a ≤ b+c) (hb' : b ≤ a+c) (hc' : c ≤ a+b)
    (hx' : |x| ≤ a) (hy' : |y| ≤ b) (hw' : |w| ≤ c)
    (hl : 0 ≤ L) (hl' : 49/100 < h → (slope3 s-slope3 t)/4*z ≤ L) :
    Vote a b c x y w W (root U*L) (payout r s t R z h U L) := by
  apply Vote.abs
  apply Vote.swap
  apply Vote.abs
  apply Vote.swap
  apply Vote.turn
  apply Vote.swap
  apply Vote.abs
  apply Vote.swap
  apply Vote.turn
  have hm := (div_le_one ha).mpr hx'
  have hn := (div_le_one hb).mpr hy'
  have hk := (div_le_one hc).mpr hw'
  rw [← div_mul_cancel₀ |x| ha.ne',← div_mul_cancel₀ |y| hb.ne',← div_mul_cancel₀ |w| hc.ne']
  rcases le_total (|y|/b) (|x|/a) with hq|hq
  · exact H.sorted hu hz hw hx he ha.le hb.le hc.le ha' hb' hc' hm hq
      (by positivity) (by positivity) hk hl hl'
  exact (H.sorted hu hz hw (by linarith only [hx]) (by linarith only [he])
    hb.le ha.le hc.le hb' ha' (by linarith only [hc']) hn hq
    (by positivity) (by positivity) hk hl hl').swap

end CondensedApex.Roll
