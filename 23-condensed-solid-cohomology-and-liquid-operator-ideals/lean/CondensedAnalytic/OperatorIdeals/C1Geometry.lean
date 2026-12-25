import CondensedAnalytic.LiquidTheory.PriceGap
import CondensedAnalytic.LiquidTheory.StripScalar

/-! The two sharp supporting inequalities for the weighted two by two example.
The distance is the sum of four entrywise absolute values. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.C1
open CondensedAnalytic.LiquidTheory.Price
variable {a b c d x y z t A B W : ℝ}

def gain (A B a x : ℝ) := (A+B)*overlap a x - A*|x|

lemma side (hB : 0 < B) (hAB : B ≤ A) (hw : 0 < W)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₁ : a+W ≤ A*(A+B)) (h₂ : B*a ≤ A*W) (h₃ : b ≤ W) (h₄ : c ≤ W)
    (ht : t ≤ 0) (hm : |y| * |z| = |x| * |t|) :
    gain A B a x + gain A B b y + gain A B c z + gain A B d t ≤ B*A*(A+B) := by
  have hy := overlap_nonneg hb y
  have hz := overlap_nonneg hc z
  have hY := (overlap_cap hb y).trans h₃
  have hZ := (overlap_cap hc z).trans h₄
  have hP := mul_le_mul (overlap_abs b y) (overlap_abs c z) hz (abs_nonneg _)
  rw [hm] at hP
  have hA := hB.trans_le hAB
  have hx := sub_nonneg.mpr (overlap_abs a x)
  have he : B*(overlap b y + overlap c z - W) ≤
      A*|t| + B*(|x| - overlap a x) := by
    rcases le_total W |t| with h|h
    · apply le_add_of_le_of_nonneg _ (mul_nonneg hB.le hx)
      exact mul_le_mul_of_nonneg_left (by linarith only [hY,hZ,h] :
        overlap b y + overlap c z - W ≤ |t|) hB.le
        |>.trans (mul_le_mul_of_nonneg_right hAB (abs_nonneg t))
    have hu := mul_nonneg (sub_nonneg.mpr hY) (sub_nonneg.mpr hZ)
    have hv := mul_le_mul_of_nonneg_left h hx
    have hl := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (overlap_cap ha x) hB.le).trans h₂) (abs_nonneg t)
    apply le_of_mul_le_mul_left _ hw
    linarith only [mul_le_mul_of_nonneg_left hP hB.le, mul_nonneg hB.le hu,
      mul_le_mul_of_nonneg_left hv hB.le, hl]
  unfold gain
  rw [overlap_zero hd ht]
  linarith only [he, mul_nonneg (sub_nonneg.mpr hAB) hx,
    mul_le_mul_of_nonneg_left ((add_le_add_left (overlap_cap ha x) W).trans h₁) hB.le,
    mul_le_mul_of_nonneg_left (overlap_abs b y) hA.le,
    mul_le_mul_of_nonneg_left (overlap_abs c z) hA.le]

theorem affine (hB : 0 < B) (hAB : B ≤ A) (hm : x*t = y*z) :
    (A+B)*(A^2+B^2) ≤ (A-B)*norm4 x y z t +
      (A+B)*norm4 (A^2-x) (A*B-y) (A*B-z) (-(B^2)-t) := by
  have hA := hB.trans_le hAB
  have he : |y| * |z| = |x| * |-t| := by rw [abs_neg,← abs_mul,← abs_mul,hm]
  have hab : A*B ≤ A^2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hAB hA.le
  have hba : B^2 ≤ A*B := by rw [sq]; exact mul_le_mul_of_nonneg_right hAB hB.le
  have hk : B*(A*B) ≤ A*A^2 := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by rw [← sq]; exact hba.trans hab) hA.le
  have hs : gain A B (A^2) x + gain A B (A*B) y + gain A B (A*B) z +
      gain A B (B^2) (-t) ≤ B*A*(A+B) := by
    by_cases h : 0 ≤ t
    · exact side hB hAB (W := A*B) (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (by linarith) (by linarith) le_rfl le_rfl
        (neg_nonpos.mpr h) he
    by_cases hy : y ≤ 0
    · have hh := side hB hAB (a := A*B) (b := A^2) (c := B^2) (d := A*B) (x := z)
        (y := x) (z := -t) (W := A^2) (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (by linarith) hk le_rfl (hba.trans hab)
        hy (by rw [← he,mul_comm])
      linarith
    by_cases hz : z ≤ 0
    · have hh := side hB hAB (a := A*B) (b := A^2) (c := B^2) (d := A*B) (x := y)
        (y := x) (z := -t) (W := A^2) (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (by linarith) hk le_rfl (hba.trans hab) hz he.symm
      linarith
    have hx : x ≤ 0 := le_of_not_gt fun h' =>
      (mul_neg_of_pos_of_neg h' (lt_of_not_ge h)).not_ge
        (hm.symm ▸ (mul_pos (lt_of_not_ge hy) (lt_of_not_ge hz)).le)
    have hh := side hB hAB (a := B^2) (b := A*B) (c := A*B) (d := A^2) (x := -t)
      (y := y) (z := z) (W := A*B) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by linarith)
      (by linarith only [mul_le_mul_of_nonneg_left (hba.trans hab) hB.le]) le_rfl le_rfl
      hx (by rw [he,mul_comm])
    linarith
  unfold gain overlap at hs
  have ht : |-(B^2)-t| = |B^2- -t| := by rw [← abs_neg (-(B^2)-t)]; congr 1; ring
  unfold norm4
  rw [ht]
  rw [abs_neg t] at hs
  linarith only [hs]


lemma left_null (hm : x*t = y*z) :
    ∃ u v : ℝ, 0 < max |u| |v| ∧ u*x+v*z = 0 ∧ u*y+v*t = 0 := by
  by_cases hx : x = 0
  · by_cases hz : z = 0
    · by_cases hy : y = 0
      · exact ⟨1,0,by norm_num,by simp [hx],by simp [hy]⟩
      refine ⟨t,-y,lt_max_of_lt_right (by rw [abs_neg]; exact abs_pos.mpr hy),?_,?_⟩
      · simp [hx,hz]
      · ring
    exact ⟨z,-x,lt_max_of_lt_left (abs_pos.mpr hz),by ring,by linarith⟩
  exact ⟨z,-x,lt_max_of_lt_right (by rw [abs_neg]; exact abs_pos.mpr hx),by ring,by linarith⟩

theorem distance (hB : 0 < B) (hAB : B ≤ A) (hm : x*t = y*z) :
    2*B^2 ≤ norm4 (A^2-x) (A*B-y) (A*B-z) (-(B^2)-t) := by
  obtain ⟨u,v,h,h₁,h₂⟩ := left_null hm
  have hA := hB.trans_le hAB
  let M := max |u| |v|
  have hs (r s : ℝ) : |u*r+v*s| ≤ M*(|r|+|s|) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))
  have hf := hs (A^2-x) (A*B-z)
  have hg := hs (A*B-y) (-(B^2)-t)
  rw [show u*(A^2-x)+v*(A*B-z) = A*(A*u+B*v) by linarith only [h₁],
    abs_mul,abs_of_pos hA] at hf
  rw [show u*(A*B-y)+v*(-(B^2)-t) = B*(A*u-B*v) by linarith only [h₂],
    abs_mul,abs_of_pos hB] at hg
  have hl : 2*B*M ≤ |A*u+B*v|+|A*u-B*v| := by
    unfold M
    rcases le_total |u| |v| with e|e
    · rw [max_eq_right e]
      have hk := abs_sub (A*u+B*v) (A*u-B*v)
      rw [show A*u+B*v-(A*u-B*v) = (2*B)*v by ring,abs_mul,abs_of_pos (by positivity : 0 < 2*B)] at hk
      exact hk
    rw [max_eq_left e]
    have hk := abs_add_le (A*u+B*v) (A*u-B*v)
    rw [show A*u+B*v+(A*u-B*v) = (2*A)*u by ring,abs_mul,abs_of_pos (by positivity : 0 < 2*A)] at hk
    exact (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans hk
  apply le_of_mul_le_mul_left _ h
  change M * _ ≤ M * _
  unfold norm4
  linarith only [mul_le_mul_of_nonneg_left hl hB.le,hf,hg,
    mul_le_mul_of_nonneg_right hAB (abs_nonneg (A*u+B*v))]

end CondensedAnalytic.OperatorIdeals.C1
