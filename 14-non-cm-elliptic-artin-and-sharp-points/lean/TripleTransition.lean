import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace TripleTransition

theorem full (s a b : ℝ) (hs : 7 ≤ s) (ha : b ≤ a) (h : s*a+2*b ≤ s) :
    6*(a+b) ≤ 12*s/(s+2) := by
  rw [le_div_iff₀ (by linarith)]
  linarith only [h,mul_nonneg (show 0 ≤ s-2 by linarith) (sub_nonneg.mpr ha)]

theorem paired (s a b : ℝ) (hs : 7 ≤ s) (ha : b ≤ a) (h : s*a+b ≤ s) :
    6*a+4*b ≤ 12*s/(s+2) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : (6*a+4*b)*(s+1) ≤ 10*s := by
    linarith only [h,mul_nonneg (show 0 ≤ 4*s-6 by linarith) (sub_nonneg.mpr ha)]
  apply le_of_mul_le_mul_right _ (show 0 < s+1 by linarith)
  linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ s+2 by linarith),
    mul_nonneg (show 0 ≤ s by linarith) (show 0 ≤ s-4 by linarith)]

theorem cheap (s : ℝ) (hs : 7 ≤ s) : 9 ≤ 12*s/(s+2) := by
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem high (a b d c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a+d*b ≤ 1) (hc : c ≤ 9*d) : 6*a+c*b ≤ 9 := by
  linarith only [ha,h,mul_le_mul_of_nonneg_right hc hb]

theorem second (a b : ℝ) (h : a+b ≤ 1) (hh : b ≤ a) :
    6*a+10*b ≤ 8 := by linarith

theorem identity (s b : ℝ) (hs : 7 ≤ s) (h : 12*s/(s+2) ≤ 10*b) :
    s ≤ (s+2)*b := by
  rw [div_le_iff₀ (by linarith)] at h
  linarith

theorem balance (s : ℝ) (hs : 7 ≤ s) :
    1-s*((s+2)/(2*s*(s+14))) = (s+26)/(2*(s+14)) ∧
    1/2 + 12*s/(s+2)*((s+2)/(2*s*(s+14))) = (s+26)/(2*(s+14)) ∧
    1/2 + 6*(1/(s+14)) = (s+26)/(2*(s+14)) := by
  have hp : 0 < s := by linarith
  repeat' constructor
  all_goals (field_simp; ring)

theorem plateau (s z : ℝ) (hs : 7 ≤ s) :
    max (1-s*z) (1/2+6*z) ≤ (s+26)/(2*(s+14)) ↔
    (s+2)/(2*s*(s+14)) ≤ z ∧ z ≤ 1/(s+14) := by
  have h := balance s hs
  have hp : 0 < s := by linarith
  rw [max_le_iff,← h.1]
  constructor
  · intro ha
    constructor
    · exact le_of_mul_le_mul_left (by linarith only [ha.1]) hp
    · linarith only [ha.2,h.1,h.2.2]
  · rintro ⟨ha,hb⟩
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left ha hp.le],
      by linarith only [h.1,h.2.2,hb]⟩

theorem decorrelation (p q : ℝ) (h : p ≤ q) :
    (1-q) - (1-p)*(1-q) = min p q * (1-q) := by
  rw [min_eq_left h]
  ring

theorem covariance (s w : ℝ) (h : 2*(s+14)*w=1) :
    (2-s)*w-16*w = -(1/2) ∧ 1+(2-s)*w-4*w = 1-(s+2)*w := by
  constructor <;> linarith

end TripleTransition
#print axioms TripleTransition.full
#print axioms TripleTransition.paired
#print axioms TripleTransition.cheap
#print axioms TripleTransition.high
#print axioms TripleTransition.second
#print axioms TripleTransition.identity
#print axioms TripleTransition.balance
#print axioms TripleTransition.plateau
#print axioms TripleTransition.decorrelation
#print axioms TripleTransition.covariance
