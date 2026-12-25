import CondensedAnalytic.LiquidTheory.NuclearProduct

/-! A rank-one perturbation of the weighted two-by-two sign array
cannot align all four signs at once. The bound is affine in the
entrywise norm of the perturbation. -/
noncomputable section
namespace CondensedAnalytic.LiquidTheory.Price
variable {a b c d x y z t : ℝ}

def overlap (a x : ℝ) := (a + |x| - |a-x|)/2

lemma overlap_nonneg (ha : 0 ≤ a) (x : ℝ) : 0 ≤ overlap a x := by
  have h := abs_sub a x
  rw [abs_of_nonneg ha] at h
  unfold overlap
  linarith

lemma overlap_abs (a x : ℝ) : overlap a x ≤ |x| := by
  unfold overlap
  linarith [le_abs_self (a-x),le_abs_self x]

lemma overlap_cap (ha : 0 ≤ a) (x : ℝ) : overlap a x ≤ a := by
  have h := abs_sub_abs_le_abs_sub x a
  rw [abs_sub_comm,abs_of_nonneg ha] at h
  unfold overlap
  linarith

lemma overlap_zero (ha : 0 ≤ a) (hx : x ≤ 0) : overlap a x = 0 := by
  unfold overlap
  rw [abs_of_nonpos hx,abs_of_nonneg (sub_nonneg.mpr (hx.trans ha))]
  ring

def score (a x : ℝ) := 13 * overlap a x - 9 * |x|

lemma bad_side {W : ℝ} (hw : 0 < W) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (h₁ : a+W ≤ 117) (h₂ : 4*a ≤ 9*W) (h₃ : b ≤ W) (h₄ : c ≤ W)
    (ht : t ≤ 0) (hm : |y| * |z| = |x| * |t|) :
    score a x + score b y + score c z + score d t ≤ 468 := by
  have hy := overlap_nonneg hb y
  have hz := overlap_nonneg hc z
  have hY := (overlap_cap hb y).trans h₃
  have hZ := (overlap_cap hc z).trans h₄
  have hP := mul_le_mul (overlap_abs b y) (overlap_abs c z) hz (abs_nonneg _)
  rw [hm] at hP
  have he : 4*(overlap b y + overlap c z - W) ≤
      9*|t| + 4*(|x| - overlap a x) := by
    rcases le_total W |t| with h|h
    · linarith [overlap_abs a x]
    have hu := mul_nonneg (sub_nonneg.mpr hY) (sub_nonneg.mpr hZ)
    have hv := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (overlap_abs a x))
    have hl := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (overlap_cap ha x)
      (by norm_num : (0:ℝ) ≤ 4)).trans h₂) (abs_nonneg t)
    apply le_of_mul_le_mul_left _ hw
    linarith
  unfold score
  rw [overlap_zero hd ht]
  linarith [overlap_abs a x,overlap_cap ha x,overlap_abs b y,overlap_abs c z]

theorem obstruction (x y z t : ℝ) (hm : x*t = y*z) :
    1261 ≤ 5 * (|x|+|y|+|z|+|t|) +
      13 * (|81-x|+|36-y|+|36-z|+|-16-t|) := by
  have he : |y| * |z| = |x| * |-t| := by rw [abs_neg,← abs_mul,← abs_mul,hm]
  have hs : score 81 x + score 36 y + score 36 z + score 16 (-t) ≤ 468 := by
    by_cases h : 0 ≤ t
    · exact bad_side (W := 36) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (neg_nonpos.mpr h) he
    by_cases hy : y ≤ 0
    · have hh := bad_side (a := 36) (b := 81) (c := 16) (d := 36) (x := z)
        (y := x) (z := -t) (W := 81) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hy (by rw [← he,mul_comm])
      linarith
    by_cases hz : z ≤ 0
    · have hh := bad_side (a := 36) (b := 81) (c := 16) (d := 36) (x := y)
        (y := x) (z := -t) (W := 81) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hz he.symm
      linarith
    have hx : x ≤ 0 := le_of_not_gt fun h' =>
      (mul_neg_of_pos_of_neg h' (lt_of_not_ge h)).not_ge
        (hm.symm ▸ (mul_pos (lt_of_not_ge hy) (lt_of_not_ge hz)).le)
    have hh := bad_side (a := 16) (b := 36) (c := 36) (d := 81) (x := -t)
      (y := y) (z := z) (W := 36) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hx (by rw [he,mul_comm])
    linarith
  unfold score overlap at hs
  have ht : |-16-t| = |16- -t| := by rw [← abs_neg (-16-t)]; congr 1; ring
  rw [ht]
  rw [abs_neg t] at hs
  linarith

end CondensedAnalytic.LiquidTheory.Price
