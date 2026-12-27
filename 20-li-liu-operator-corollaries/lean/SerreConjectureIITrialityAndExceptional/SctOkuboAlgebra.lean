import SerreConjectureIITrialityAndExceptional.SctOkuboFlex
import SerreConjectureIITrialityAndExceptional.SctOkuboLinear
import SerreConjectureIITrialityAndExceptional.SctOkuboTrace
import SerreConjectureIITrialityAndExceptional.SctOkuboForm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Okubo

variable {K : Type} [Field K]
variable (w : K)

theorem regular [NeZero (3 : K)] (x : Space K) (hx : ∀ y, polar x y = 0) : x = 0 := by
  have h (y : Space K) : t x y = 0 := (div_eq_zero_iff.mp (hx y)).resolve_right (NeZero.ne _)
  have h0 := h ![2,-0,0,0,-1,0,0,0]
  have h4 := h ![-1,0,0,0,2,0,0,0]
  simp [t] at h0 h4
  funext i
  fin_cases i
  · change x 0 = 0
    apply mul_left_cancel₀ (NeZero.ne (3 : K))
    linear_combination h0
  · simpa [t] using h ![0, 0, 0, 1, 0, 0, 0, 0]
  · simpa [t] using h ![0, 0, 0, 0, 0, 0, 1, 0]
  · simpa [t] using h ![0, 1, 0, 0, 0, 0, 0, 0]
  · change x 4 = 0
    apply mul_left_cancel₀ (NeZero.ne (3 : K))
    linear_combination h4
  · simpa [t] using h ![0, 0, 0, 0, 0, 0, 0, 1]
  · simpa [t] using h ![0, 0, 1, 0, 0, 0, 0, 0]
  · simpa [t] using h ![0, 0, 0, 0, 0, 1, 0, 0]

variable [NeZero (2 : K)] [NeZero (3 : K)]

theorem left (h : w ^ 2 + w + 1 = 0) (x y : Space K) :
    mul w (mul w x y) x = norm x • y := by
  have hl (s : K) (u v : Space K) : raw w (s • u) v = s • raw w u v := by
    have hh := smulL w s u v
    unfold mul at hh
    rw [smul_comm s] at hh
    exact (smul_right_injective _ (inv_ne_zero (NeZero.ne (3 : K)))) hh
  unfold mul norm
  rw [hl]
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  have hs : (6 : K) ≠ 0 := by
    rw [show (6 : K) = 2 * 3 by ring]
    exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
  field_simp
  linear_combination 3 * raw_left w h x y i

theorem right (h : w ^ 2 + w + 1 = 0) (x y : Space K) :
    mul w x (mul w y x) = norm x • y := by
  rw [← opposite w y x, ← opposite w, left]
  linear_combination h

def algebra (h : w ^ 2 + w + 1 = 0) : SymCompAlgebra K (Space K) where
  mul := mul w
  n := norm
  b := polar
  addL := addL w
  addR := addR w
  smulL := smulL w
  smulR := smulR w
  polar := expand
  quad := quad
  scale := scale
  linear := linear
  regular := regular
  assoc := assoc w
  left := left w h
  right := right w h
  comp := composition_of_flex _ _ _ (NeZero.ne _) diagonal scale (cyclic w) (left w h)

end SerreConjectureIITrialityAndExceptional.Okubo
