import SerreConjectureIITrialityAndExceptional.SctTraceless

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Okubo

variable {K : Type} [Field K]
variable (w : K)

def tau (x : Space K) : Space K :=
  ![x 0, w^2 * x 1, w * x 2, w * x 3, x 4, w^2 * x 5, w^2 * x 6, w * x 7]

theorem cube (h : w ^ 2 + w + 1 = 0) : w ^ 3 = 1 := by
  linear_combination (w - 1) * h

theorem conjugation (h : w ^ 2 + w + 1 = 0) (x : Space K) :
    let d := Matrix.diagonal ![1,w,w^2]
    let e := Matrix.diagonal ![1,w^2,w]
    d.det = 1 ∧ d * e = 1 ∧ mat (tau w x) = d * mat x * e := by
  have h3 := cube w h
  dsimp
  refine ⟨?_,?_,?_⟩
  · simp [Matrix.det_diagonal, Fin.prod_univ_succ]
    linear_combination h3
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp <;> linear_combination h3
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [tau, mat, Matrix.mul_diagonal, Matrix.diagonal_mul] <;>
      ring_nf <;> simp [h3, show w^4 = w by linear_combination w*h3]

theorem period (h : w ^ 2 + w + 1 = 0) (x : Space K) :
    tau w (tau w (tau w x)) = x := by
  have h3 := cube w h
  have h6 : w ^ 6 = 1 := by rw [show 6 = 3*2 by decide, pow_mul, h3, one_pow]
  funext i
  fin_cases i <;> simp [tau] <;> ring_nf <;> simp [h3,h6]

theorem moves [NeZero (3 : K)] (h : w ^ 2 + w + 1 = 0) :
    ∃ x, tau w x ≠ x := by
  refine ⟨![0,0,1,0,0,0,0,0], fun e => ?_⟩
  have hw : w = 1 := by simpa [tau] using congrFun e 2
  rw [hw] at h
  apply NeZero.ne (3 : K)
  linear_combination h

end SerreConjectureIITrialityAndExceptional.Okubo
