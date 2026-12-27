module
public import QuarticAndSexticTwistsMordell.QstOrbitCheck

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

def cStep (T S : ℤ) (w : Trio) : Trio := (w.2.2,w.1-S*w.2.2,w.2.1+T*w.2.2)
def cInv (T S : ℤ) (w : Trio) : Trio := (S*w.1+w.2.1,w.2.2-T*w.1,w.1)
def cNorm (T S : ℤ) (w : Trio) : ℤ :=
  let a := w.1
  let b := w.2.1
  let c := w.2.2
  a^3+b^3+c^3+T*a^2*b+(T^2-2*S)*a^2*c+S*a*b^2+(S*T-3)*a*b*c+
    (S^2-2*T)*a*c^2+T*b^2*c+S*b*c^2

def cOrbit (T S : ℤ) (w : Trio) : Prop :=
  ∃ i j : ℕ, (cStep T S)^[i] w = (cStep T S)^[j] (1,0,0)

lemma cLeft (T S : ℤ) : Function.LeftInverse (cInv T S) (cStep T S) := by
  intro w
  ext <;> simp [cInv,cStep]

lemma cRight (T S : ℤ) : Function.RightInverse (cInv T S) (cStep T S) := by
  intro w
  ext <;> simp [cInv,cStep]

lemma cLinear (T S : ℤ) : tLinear (cStep T S) := by
  intro a b n
  ext <;> simp [cStep] <;> ring

lemma cNormStep (T S : ℤ) (w : Trio) : cNorm T S (cStep T S w) = cNorm T S w := by
  simp only [cNorm, cStep]
  ring

noncomputable def cReal (x : ℝ) (w : Trio) : ℝ := w.1 + x*w.2.1 + x^2*w.2.2
noncomputable def cHeight (T S : ℤ) (x : ℝ) (w : Trio) : ℝ :=
  let a : ℝ := w.1
  let b : ℝ := w.2.1
  let c : ℝ := w.2.2
  let t : ℝ := T
  let s : ℝ := S
  3*a^2+2*t*a*b+2*(t^2-2*s)*a*c+
    (2*s-2*t*x+3*x^2)*b^2+2*(s*t-(s+t^2)*x+2*t*x^2)*b*c+
    (2*s^2-t+(3-3*s*t)*x+(s+t^2)*x^2)*c^2

lemma cProduct {x : ℝ} {T S : ℤ} (h : x^3-T*x^2+S*x-1=0) (w : Trio) :
    cReal x w * (cHeight T S x w - cReal x w ^ 2) = 2*cNorm T S w := by
  rcases w with ⟨a,b,c⟩
  simp only [cHeight,cReal,cNorm]
  push_cast
  linear_combination (2*S*b*c^2 - 3*T*a*c^2 + 2*T*b^2*c - 6*a*b*c + 2*b^3 - c^3*x^3 +
    2*c^3 + x^2*(-T*c^3-3*b*c^2) + x*(2*S*c^3+T*b*c^2-3*a*c^2))*h

lemma cDecrease {x : ℝ} {T S : ℤ} (h : x^3-T*x^2+S*x-1=0)
    (hl : 1/40 ≤ x) (hu : x ≤ 1/8)
    (w : Trio) (hn : cNorm T S w = 1) (hw : 26 < cHeight T S x w) :
    cHeight T S x (cStep T S w) + 1 < cHeight T S x w ∨
    cHeight T S x (cInv T S w) + 1 < cHeight T S x w := by
  let t := cReal x w
  let s := cHeight T S x w - t^2
  have ht : t*s = 2 := by
    have he := cProduct h w
    rw [hn] at he
    simpa only [Int.cast_one,mul_one] using he
  have ht0 : t ≠ 0 := by intro he; rw [he] at ht; norm_num at ht
  have hts : cHeight T S x w = t^2 + s := by unfold s; ring
  by_cases ha : t^2 ≤ 81/4
  · right
    have hs : 0 < s := by linarith
    have hb : 0 < t := pos_of_mul_pos_left (by linarith : 0 < t*s) hs.le
    have hc : t < 1 := by nlinarith
    have hd : 24 < s := by nlinarith
    have he : t ≤ 1/12 := by nlinarith
    have hz : t = x*cReal x (cInv T S w) := by
      simp only [t,cReal,cInv]
      push_cast
      linear_combination -w.1*h
    have hv : cHeight T S x (cInv T S w) - cReal x (cInv T S w)^2 = x*s := by
      have h₁ := cProduct h (cInv T S w)
      rw [← cNormStep T S (cInv T S w),cRight T S w,hn,Int.cast_one,mul_one] at h₁
      apply mul_left_cancel₀ (show cReal x (cInv T S w) ≠ 0 by
        intro eq; rw [eq,mul_zero] at hz;exact ht0 hz)
      linear_combination h₁ - ht + s*hz
    have hp : 0 ≤ cReal x (cInv T S w) :=
      nonneg_of_mul_nonneg_right (by rw [← hz];exact hb.le) (by linarith : 0 < x)
    have hq : cReal x (cInv T S w) ≤ 4 := by nlinarith
    nlinarith
  · left
    have hs : s ≤ 4/9 := by
      have h₁ : t^2*s^2 = 4 := by rw [← mul_pow,ht]; norm_num
      have h₂ : s^2 ≤ 16/81 := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ t^2-81/4) (sq_nonneg s)]
      nlinarith
    have hz : cReal x (cStep T S w) = x*t := by
      simp only [t,cReal,cStep]
      push_cast
      linear_combination -w.2.2*h
    have hv : x * (cHeight T S x (cStep T S w) - cReal x (cStep T S w)^2) = s := by
      have h₁ := cProduct h (cStep T S w)
      rw [cNormStep,hn,Int.cast_one,mul_one,hz] at h₁
      apply mul_left_cancel₀ ht0
      rw [hz]
      linear_combination h₁ - ht
    have hp : cHeight T S x (cStep T S w) - cReal x (cStep T S w)^2 ≤ s + 18 := by
      by_contra! hn'
      have he : 0 < cHeight T S x (cStep T S w) - cReal x (cStep T S w)^2 := by
        by_contra! hle
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1-x) hle]
      nlinarith
    have hq : cReal x (cStep T S w)^2 ≤ t^2/64 := by
      rw [hz,mul_pow]
      nlinarith [mul_nonneg (by nlinarith : 0 ≤ 1/64 - x^2) (sq_nonneg t)]
    linarith

end QuarticAndSexticTwistsMordell
