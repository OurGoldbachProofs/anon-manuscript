module
public import QuarticAndSexticTwistsMordell.QstOrbitCheck

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

noncomputable def tReal (x : ℝ) (w : Trio) : ℝ :=
  w.1 + x * w.2.1 + (x^2+x-2)/2 * w.2.2

noncomputable def tHeight (x : ℝ) (w : Trio) : ℝ :=
  3*(w.1 : ℝ)^2 + (3*x^2-6)*(w.2.1 : ℝ)^2 + (3*x^2+3*x-6)*w.2.1*w.2.2 -
    6*x*(w.2.2 : ℝ)^2

lemma tRealRoot :
    ∃ x : ℝ, x^3 - 3*x + 10 = 0 ∧ -2.613 ≤ x ∧ x ≤ -2.612 := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (-2.613:ℝ) ≤ -2.612)
    (f := fun t => t^3 - 3*t + 10) (by fun_prop) (show (0:ℝ) ∈ Set.Icc _ _ from
      ⟨by norm_num,by norm_num⟩)
  exact ⟨x,he,hx⟩

lemma tHeightLow {x : ℝ} (h : -2.613 ≤ x) (h' : x ≤ -2.612) (w : Trio) :
    3*(w.1 : ℝ)^2 + 9*(w.2.1 : ℝ)^2 + 9*(w.2.2 : ℝ)^2 ≤ tHeight x w := by
  have h₀ : 0 ≤ 3*x^2 + 3*x - 6 := by nlinarith
  have h₁ : 0 ≤ 3*x^2 - 6 - 9 - (3*x^2 + 3*x - 6)/2 := by nlinarith
  have h₂ : 0 ≤ -6*x - 9 - (3*x^2 + 3*x - 6)/2 := by nlinarith
  unfold tHeight
  linarith [mul_nonneg h₀ (sq_nonneg ((w.2.1:ℝ)+w.2.2)),
    mul_nonneg h₁ (sq_nonneg (w.2.1:ℝ)), mul_nonneg h₂ (sq_nonneg (w.2.2:ℝ))]

lemma tProduct {x : ℝ} (e : x^3 - 3*x + 10 = 0) (w : Trio) :
    tReal x w * (tHeight x w - tReal x w ^ 2) = 2 * cubicNorm w := by
  rcases w with ⟨a,b,c⟩
  simp only [tHeight,tReal,cubicNorm]
  push_cast
  linear_combination (-3*a*b*c - 3*a*c^2*x/4 - 3*a*c^2/2 + 2*b^3 + 3*b^2*c + 3*b*c^2 -
    c^3*x^3/8 - 3*c^3/2 + x^2*(-3*b*c^2/4 - 3*c^3/8)) * e

lemma tUScale {x : ℝ} (e : x^3 - 3*x + 10 = 0) (w : Trio) :
    tReal x (uStep w) = (x^2+x-4)/2 * tReal x w := by
  simp only [tReal, uStep]
  push_cast
  linear_combination (-w.2.1/2 - w.2.2*x/4 - w.2.2/2) * e

lemma tVScale {x : ℝ} (e : x^3 - 3*x + 10 = 0) (w : Trio) :
    tReal x (vStep w) = (3-2*x+(x^2+x-2)/2) * tReal x w := by
  simp only [tReal, vStep]
  push_cast
  linear_combination (-w.2.1/2 - w.2.2*x/4 + w.2.2/2) * e

lemma uNorm (w : Trio) : cubicNorm (uStep w) = cubicNorm w := by
  simp only [cubicNorm,uStep]
  ring

lemma vNorm (w : Trio) : cubicNorm (vStep w) = cubicNorm w := by
  rw [← uNorm (vStep w), uvStep]

lemma tScaleBound {x : ℝ} (e : x^3 - 3*x + 10 = 0) {w z : Trio}
    (hw : cubicNorm w = 8) (hz : cubicNorm z = 8) {r : ℝ} (hr : tReal x z = r * tReal x w) :
    r * (tHeight x z - tReal x z ^ 2) = tHeight x w - tReal x w ^ 2 := by
  have ht := tProduct e w
  have h := tProduct e z
  rw [hw] at ht
  rw [hz, hr] at h
  have hn : tReal x w ≠ 0 := by intro he; rw [he] at ht; norm_num at ht
  apply mul_left_cancel₀ hn
  rw [hr]
  linear_combination h - ht

lemma tHeightReduce {x : ℝ} (e : x^3 - 3*x + 10 = 0) (h : -2.613 ≤ x) (h' : x ≤ -2.612)
    (w : Trio) (hw : cubicNorm w = 8) (hh : 96 < tHeight x w) :
    tHeight x (uStep w) + 1 < tHeight x w ∨ tHeight x (vStep w) + 1 < tHeight x w := by
  let t := tReal x w
  let s := tHeight x w - t^2
  have ht : t*s = 16 := by
    have h₀ := tProduct e w
    rw [hw] at h₀
    convert h₀ using 1
    norm_num
  have hts : tHeight x w = t^2 + s := by unfold s; ring
  by_cases ha : t^2 ≤ 64
  · right
    have hs : 32 < s := by linarith
    have hb : 0 < t := pos_of_mul_pos_left (by linarith : 0 < t*s) (by linarith)
    have hc : t < 1/2 := by nlinarith
    let r := 3-2*x+(x^2+x-2)/2
    have hl : 8 ≤ r := by unfold r; nlinarith
    have hu : r ≤ 10 := by unfold r; nlinarith
    have he : tReal x (vStep w) = r * t := tVScale e w
    have he' : r * (tHeight x (vStep w) - tReal x (vStep w)^2) = s :=
      tScaleBound e hw ((vNorm w).trans hw) he
    have hp : 0 ≤ tHeight x (vStep w) - tReal x (vStep w)^2 :=
      nonneg_of_mul_nonneg_right (by linarith : 0 ≤ r * _) (by linarith : 0 < r)
    have hq : tReal x (vStep w) ^ 2 ≤ 25 := by
      have : r*t ≤ 5 := by nlinarith
      rw [he]
      nlinarith [show 0 ≤ r*t from mul_nonneg (by linarith) hb.le]
    nlinarith
  · left
    have hs : -2 ≤ s ∧ s ≤ 2 := by
      have h₁ : t^2 * s^2 = 256 := by rw [← mul_pow,ht]; norm_num
      have h₂ : s^2 ≤ 4 := by nlinarith [mul_nonneg (by linarith : 0 ≤ t^2 - 64) (sq_nonneg s)]
      constructor <;> nlinarith
    let r := (x^2+x-4)/2
    have hl : 1/10 ≤ r := by unfold r; nlinarith
    have hu : r ≤ 1/8 := by unfold r; nlinarith
    have he : tReal x (uStep w) = r * t := tUScale e w
    have he' : r * (tHeight x (uStep w) - tReal x (uStep w)^2) = s :=
      tScaleBound e hw ((uNorm w).trans hw) he
    have hq : tReal x (uStep w) ^ 2 ≤ t^2 / 64 := by
      rw [he,mul_pow]
      nlinarith [mul_nonneg (by nlinarith : 0 ≤ 1/64 - r^2) (sq_nonneg t)]
    have hp : tHeight x (uStep w) - tReal x (uStep w)^2 ≤ 20 := by
      by_contra! hbad
      nlinarith [hs.2]
    linarith [hs.1]

end QuarticAndSexticTwistsMordell
