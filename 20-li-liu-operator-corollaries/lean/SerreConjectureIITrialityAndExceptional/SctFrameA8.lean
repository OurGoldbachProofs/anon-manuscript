import SerreConjectureIITrialityAndExceptional.SctOrbitSize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace SerreConjectureIITrialityAndExceptional.E8

def vectorsA8 : Fin 8 → Vec :=
  ![![-2,-2,0,0,0,0,0,0],
    ![-1,1,-1,-1,-1,-1,1,-1],
    ![-1,-1,-1,-1,1,1,-1,-1],
    ![-1,1,-1,1,-1,1,1,-1],
    ![-2,0,-2,0,0,0,0,0],
    ![-2,0,0,-2,0,0,0,0],
    ![-2,0,0,0,-2,0,0,0],
    ![-2,0,0,0,0,-2,0,0]]

def frameA8 : Frame where
  v := vectorsA8
  w := ![1,1,1,1,1,1,1,5]
  m := 12
  hr := by
    intro i
    unfold IsRoot valid
    fin_cases i <;> decide
  rigid := by
    intro x y h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    have h6 := h 6
    have h7 := h 7
    simp only [dot,Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6 h7
    simp [vectorsA8] at h0 h1 h2 h3 h4 h5 h6 h7
    funext i
    fin_cases i
    · change x 0 = y 0
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h1 + (-1) * h3 + (-1) * h5 + (-1) * h7
    · change x 1 = y 1
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (-2) * h0 + (-1) * h1 + (1) * h3 + (1) * h5 + (1) * h7
    · change x 2 = y 2
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (-1) * h1 + (1) * h3 + (-2) * h4 + (1) * h5 + (1) * h7
    · change x 3 = y 3
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (-1) * h1 + (1) * h3 + (-1) * h5 + (1) * h7
    · change x 4 = y 4
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (-1) * h1 + (1) * h3 + (1) * h5 + (-2) * h6 + (1) * h7
    · change x 5 = y 5
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (-1) * h1 + (1) * h3 + (1) * h5 + (-1) * h7
    · change x 6 = y 6
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (2) * h0 + (1) * h1 + (-2) * h2 + (1) * h3 + (1) * h5 + (-2) * h6 + (-1) * h7
    · change x 7 = y 7
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (-1) * h1 + (-2) * h2 + (-1) * h3 + (2) * h4 + (1) * h5 + (-1) * h7

theorem linkA8_0 :
    Nat.card (stabilizer frameA8 []) = 84 * Nat.card (stabilizer frameA8 (0::[])) := by
  apply step frameA8 [] 0 [![-2,0,-2,0,0,0,0,0],
    ![-1,-1,1,-1,1,1,1,-1],
    ![0,0,-2,0,-2,0,0,0],
    ![1,-1,1,-1,1,-1,1,-1],
    ![1,1,-1,1,-1,1,-1,-1],
    ![1,1,1,-1,1,-1,1,1],
    ![-2,0,0,0,0,0,-2,0],
    ![-1,-1,1,1,1,1,1,1],
    ![-2,0,0,0,-2,0,0,0]]
  decide +kernel

theorem linkA8_1 :
    Nat.card (stabilizer frameA8 [0]) = 45 * Nat.card (stabilizer frameA8 (1::[0])) := by
  apply step frameA8 [0] 1 [![0,0,0,0,0,0,2,-2],
    ![1,-1,-1,-1,-1,-1,1,-1],
    ![-1,1,-1,-1,-1,1,-1,-1],
    ![-1,1,-1,-1,1,1,-1,1],
    ![0,0,0,0,2,2,0,0],
    ![1,-1,-1,-1,1,1,-1,1],
    ![-1,1,-1,1,-1,-1,-1,-1],
    ![-1,1,1,1,-1,-1,-1,1]]
  decide +kernel

theorem linkA8_2 :
    Nat.card (stabilizer frameA8 [1,0]) = 12 * Nat.card (stabilizer frameA8 (2::[1,0])) := by
  apply step frameA8 [1,0] 2 [![-1,-1,-1,-1,1,1,1,1],
    ![-1,-1,-1,1,-1,1,-1,-1],
    ![-1,-1,-1,1,-1,1,1,1]]
  decide +kernel

theorem linkA8_3 :
    Nat.card (stabilizer frameA8 [2,1,0]) = 8 * Nat.card (stabilizer frameA8 (3::[2,1,0])) := by
  apply step frameA8 [2,1,0] 3 [![-1,1,-1,1,1,-1,1,-1],
    ![-1,1,1,-1,-1,1,1,-1],
    ![-1,1,1,-1,1,-1,1,-1]]
  decide +kernel

theorem linkA8_4 :
    Nat.card (stabilizer frameA8 [3,2,1,0]) = 1 * Nat.card (stabilizer frameA8 (4::[3,2,1,0])) := by
  apply step frameA8 [3,2,1,0] 4 []
  decide +kernel

theorem linkA8_5 :
    Nat.card (stabilizer frameA8 [4,3,2,1,0]) = 1 * Nat.card (stabilizer frameA8 (5::[4,3,2,1,0])) := by
  apply step frameA8 [4,3,2,1,0] 5 []
  decide +kernel

theorem linkA8_6 :
    Nat.card (stabilizer frameA8 [5,4,3,2,1,0]) = 1 * Nat.card (stabilizer frameA8 (6::[5,4,3,2,1,0])) := by
  apply step frameA8 [5,4,3,2,1,0] 6 []
  decide +kernel

theorem linkA8_7 :
    Nat.card (stabilizer frameA8 [6,5,4,3,2,1,0]) = 1 * Nat.card (stabilizer frameA8 (7::[6,5,4,3,2,1,0])) := by
  apply step frameA8 [6,5,4,3,2,1,0] 7 []
  decide +kernel

theorem orderA8 : Nat.card (regularGroup frameA8.w frameA8.m) = 362880 := by
  rw [start frameA8, linkA8_0, linkA8_1, linkA8_2, linkA8_3, linkA8_4, linkA8_5, linkA8_6, linkA8_7, last]

end SerreConjectureIITrialityAndExceptional.E8
