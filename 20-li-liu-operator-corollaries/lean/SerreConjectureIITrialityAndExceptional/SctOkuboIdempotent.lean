import SerreConjectureIITrialityAndExceptional.SctOkuboAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Okubo

variable {K : Type} [Field K]
variable (w : K)

def idem (K : Type) [Field K] : Space K := ![2,0,0,0,-1,0,0,0]

theorem square [NeZero (3 : K)] : mul w (idem K) (idem K) = idem K := by
  funext i
  fin_cases i <;> simp [idem, mul, raw, coords, mat, t] <;> field_simp <;> ring

theorem noLeftUnit [NeZero (2 : K)] [NeZero (3 : K)] (h : w ^ 2 + w + 1 = 0) :
    ¬ ∃ e, ∀ x, mul w e x = x := by
  rintro ⟨e,he⟩
  have hn : norm (idem K) = 1 := by
    have hs : (6 : K) ≠ 0 := by
      rw [show (6 : K) = 2 * 3 by ring]
      exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
    simp [norm, idem, t]
    field_simp
    ring
  have f := right w h (idem K) e
  rw [he, square, hn, one_smul] at f
  subst e
  have bad := congrFun (he ![0,0,0,0,0,1,0,0]) 5
  simp [idem, mul, raw, coords, mat, t] at bad
  field_simp at bad
  apply NeZero.ne (2 : K)
  apply mul_left_cancel₀ (NeZero.ne (3 : K))
  linear_combination -bad

end SerreConjectureIITrialityAndExceptional.Okubo
