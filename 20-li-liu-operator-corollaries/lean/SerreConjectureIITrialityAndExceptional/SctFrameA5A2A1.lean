import SerreConjectureIITrialityAndExceptional.SctOrbitSize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace SerreConjectureIITrialityAndExceptional.E8

def vectorsA5A2A1 : Fin 8 → Vec :=
  ![![-1,1,-1,-1,-1,-1,1,-1],
    ![-1,-1,-1,-1,1,1,-1,-1],
    ![-1,1,-1,1,-1,1,1,-1],
    ![-2,0,-2,0,0,0,0,0],
    ![-2,0,0,-2,0,0,0,0],
    ![-2,-2,0,0,0,0,0,0],
    ![-2,0,0,0,-2,0,0,0],
    ![-2,0,0,0,0,-2,0,0]]

def frameA5A2A1 : Frame where
  v := vectorsA5A2A1
  w := ![0,0,2,2,2,2,2,10]
  m := 24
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
    simp [vectorsA5A2A1] at h0 h1 h2 h3 h4 h5 h6 h7
    funext i
    fin_cases i
    · change x 0 = y 0
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h0 + (-1) * h2 + (-1) * h4 + (-1) * h7
    · change x 1 = y 1
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (-1) * h0 + (1) * h2 + (1) * h4 + (-2) * h5 + (1) * h7
    · change x 2 = y 2
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (-1) * h0 + (1) * h2 + (-2) * h3 + (1) * h4 + (1) * h7
    · change x 3 = y 3
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (-1) * h0 + (1) * h2 + (-1) * h4 + (1) * h7
    · change x 4 = y 4
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (-1) * h0 + (1) * h2 + (1) * h4 + (-2) * h6 + (1) * h7
    · change x 5 = y 5
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (-1) * h0 + (1) * h2 + (1) * h4 + (-1) * h7
    · change x 6 = y 6
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h0 + (-2) * h1 + (1) * h2 + (1) * h4 + (2) * h5 + (-2) * h6 + (-1) * h7
    · change x 7 = y 7
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (-1) * h0 + (-2) * h1 + (-1) * h2 + (2) * h3 + (1) * h4 + (-1) * h7

theorem linkA5A2A1_0 :
    Nat.card (stabilizer frameA5A2A1 []) = 45 * Nat.card (stabilizer frameA5A2A1 (0::[])) := by
  apply step frameA5A2A1 [] 0 [![0,0,0,0,0,0,2,-2],
    ![1,-1,-1,-1,-1,-1,1,-1],
    ![-1,1,-1,-1,-1,1,-1,-1],
    ![-1,1,-1,-1,1,1,-1,1],
    ![0,0,0,0,2,2,0,0],
    ![1,-1,-1,-1,1,1,-1,1],
    ![-1,1,-1,1,-1,-1,-1,-1],
    ![-1,1,1,1,-1,-1,-1,1]]
  decide +kernel

theorem linkA5A2A1_1 :
    Nat.card (stabilizer frameA5A2A1 [0]) = 24 * Nat.card (stabilizer frameA5A2A1 (1::[0])) := by
  apply step frameA5A2A1 [0] 1 [![-1,-1,-1,-1,1,1,1,1],
    ![1,1,-1,-1,1,1,-1,-1],
    ![1,1,-1,-1,1,1,1,1],
    ![-1,-1,-1,1,-1,1,-1,-1],
    ![-1,-1,1,1,-1,-1,-1,-1],
    ![-1,-1,1,1,-1,-1,1,1]]
  decide +kernel

theorem linkA5A2A1_2 :
    Nat.card (stabilizer frameA5A2A1 [1,0]) = 8 * Nat.card (stabilizer frameA5A2A1 (2::[1,0])) := by
  apply step frameA5A2A1 [1,0] 2 [![-1,1,-1,1,1,-1,1,-1],
    ![-1,1,1,-1,-1,1,1,-1],
    ![-1,1,1,-1,1,-1,1,-1]]
  decide +kernel

theorem linkA5A2A1_3 :
    Nat.card (stabilizer frameA5A2A1 [2,1,0]) = 1 * Nat.card (stabilizer frameA5A2A1 (3::[2,1,0])) := by
  apply step frameA5A2A1 [2,1,0] 3 []
  decide +kernel

theorem linkA5A2A1_4 :
    Nat.card (stabilizer frameA5A2A1 [3,2,1,0]) = 1 * Nat.card (stabilizer frameA5A2A1 (4::[3,2,1,0])) := by
  apply step frameA5A2A1 [3,2,1,0] 4 []
  decide +kernel

theorem linkA5A2A1_5 :
    Nat.card (stabilizer frameA5A2A1 [4,3,2,1,0]) = 1 * Nat.card (stabilizer frameA5A2A1 (5::[4,3,2,1,0])) := by
  apply step frameA5A2A1 [4,3,2,1,0] 5 []
  decide +kernel

theorem linkA5A2A1_6 :
    Nat.card (stabilizer frameA5A2A1 [5,4,3,2,1,0]) = 1 * Nat.card (stabilizer frameA5A2A1 (6::[5,4,3,2,1,0])) := by
  apply step frameA5A2A1 [5,4,3,2,1,0] 6 []
  decide +kernel

theorem linkA5A2A1_7 :
    Nat.card (stabilizer frameA5A2A1 [6,5,4,3,2,1,0]) = 1 * Nat.card (stabilizer frameA5A2A1 (7::[6,5,4,3,2,1,0])) := by
  apply step frameA5A2A1 [6,5,4,3,2,1,0] 7 []
  decide +kernel

theorem orderA5A2A1 : Nat.card (regularGroup frameA5A2A1.w frameA5A2A1.m) = 8640 := by
  rw [start frameA5A2A1, linkA5A2A1_0, linkA5A2A1_1, linkA5A2A1_2, linkA5A2A1_3, linkA5A2A1_4, linkA5A2A1_5, linkA5A2A1_6, linkA5A2A1_7, last]

end SerreConjectureIITrialityAndExceptional.E8
