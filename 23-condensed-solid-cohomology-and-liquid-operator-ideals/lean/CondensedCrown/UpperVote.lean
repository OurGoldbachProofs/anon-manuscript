import CondensedCrown.UpperMix

noncomputable section
namespace CondensedCrown.Cut
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price
open CondensedApex.Roll (Vote slope3)

set_option maxRecDepth 5000

variable {B : Ballot} {R h z U W x y w a b c L : ℝ}

lemma Legal.ordered (H : Legal B R) (hu : 0 < U)
    (hw : 0 ≤ W) (hx : a+b+c = U*z) (he : W+(a+b+c) = U)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ha' : a ≤ b+c) (hc' : c ≤ a+b)
    (hx' : x ≤ 1) (hy : y ≤ x) (hz' : w ≤ y) (hw' : 0 ≤ w)
    (hl : 0 ≤ h) (hl' : turnOn h*(slope3 B.s-slope3 B.t)/4*z ≤ L) :
    Vote a b c (x*a) (y*b) (w*c) W (root U*L) (B.payment z h U L) := by
  have hx₀ := hw'.trans (hz'.trans hy)
  have hy₀ := hw'.trans hz'
  have hy' := hy.trans hx'
  have hw₁ := hz'.trans hy'
  rcases le_or_gt h B.x with hh|hh
  · refine ⟨y,w,w,y,?_⟩
    simp only [sub_self,abs_zero,abs_of_nonneg hy₀,abs_of_nonneg hw',
      abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hy ha)),
      abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hz'.trans hy) ha)),
      abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hz' hb)),
      abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_right hz' hc)),
      abs_of_nonneg (add_nonneg (mul_nonneg hx₀ ha) (mul_nonneg hw' ha)),
      abs_of_nonneg (add_nonneg (mul_nonneg hy₀ hb) (mul_nonneg hw' hb)),
      abs_of_nonneg (add_nonneg (mul_nonneg hw' hc) (mul_nonneg hy₀ hc))]
    refine H.regular hu hh hl hl' hx ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  refine H.rare hu hh hx ?_ (by positivity) ?_ ?_
  · linarith only [hw,mul_le_of_le_one_left ha hx',mul_le_of_le_one_left hb hy',
      mul_le_of_le_one_left hc hw₁]
  · linarith only [he]
  linarith only [he,mul_le_of_le_one_left ha hx',mul_le_of_le_one_left hb hy',
    mul_le_of_le_one_left hc hw₁]

lemma Legal.sorted (H : Legal B R) (hu : 0 < U)
    (hw : 0 ≤ W) (hx : a+b+c = U*z) (he : W+(a+b+c) = U)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha' : a ≤ b+c) (hb' : b ≤ a+c) (hc' : c ≤ a+b)
    (hx' : x ≤ 1) (hy : y ≤ x) (hy' : 0 ≤ y) (hw' : 0 ≤ w) (hw₁ : w ≤ 1)
    (hl : 0 ≤ h) (hl' : turnOn h*(slope3 B.s-slope3 B.t)/4*z ≤ L) :
    Vote a b c (x*a) (y*b) (w*c) W (root U*L) (B.payment z h U L) := by
  rcases le_total w y with hw₂|hw₂
  · exact H.ordered hu hw hx he ha hb hc ha' hc' hx' hy hw₂ hw' hl hl'
  rcases le_total w x with hw₃|hw₃
  · exact (H.ordered hu hw (by linarith only [hx]) (by linarith only [he])
      ha hc hb (by linarith only [ha']) hb' hx' hw₃ hw₂ hy' hl hl').turn
  exact (H.ordered hu hw (by linarith only [hx]) (by linarith only [he])
    hc ha hb hc' (by linarith only [hb']) hw₁ hw₃ hy hy' hl hl').swap.turn

lemma Legal.vote (H : Legal B R) (hu : 0 < U)
    (hw : 0 ≤ W) (hx : a+b+c = U*z) (he : W+(a+b+c) = U)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha' : a ≤ b+c) (hb' : b ≤ a+c) (hc' : c ≤ a+b)
    (hx' : |x| ≤ a) (hy' : |y| ≤ b) (hw' : |w| ≤ c)
    (hl : 0 ≤ h) (hl' : turnOn h*(slope3 B.s-slope3 B.t)/4*z ≤ L) :
    Vote a b c x y w W (root U*L) (B.payment z h U L) := by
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
  · exact H.sorted hu hw hx he ha.le hb.le hc.le ha' hb' hc' hm hq
      (by positivity) (by positivity) hk hl hl'
  exact (H.sorted hu hw (by linarith only [hx]) (by linarith only [he])
    hb.le ha.le hc.le hb' ha' (by linarith only [hc']) hn hq
    (by positivity) (by positivity) hk hl hl').swap

end CondensedCrown.Cut
