import SerreConjectureIITrialityAndExceptional.SctOrbitSize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace SerreConjectureIITrialityAndExceptional.E8

def vectorsD5A3 : Fin 8 → Vec :=
  ![![-2,0,0,0,-2,0,0,0],
    ![-2,0,0,0,0,0,0,-2],
    ![-1,-1,-1,-1,-1,-1,1,1],
    ![0,-2,0,2,0,0,0,0],
    ![-2,-2,0,0,0,0,0,0],
    ![-2,0,-2,0,0,0,0,0],
    ![-2,0,0,0,0,0,-2,0],
    ![-2,0,0,0,0,-2,0,0]]

def frameD5A3 : Frame where
  v := vectorsD5A3
  w := ![0,0,0,0,2,2,2,6]
  m := 16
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
    simp [vectorsD5A3] at h0 h1 h2 h3 h4 h5 h6 h7
    funext i
    fin_cases i
    · change x 0 = y 0
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (-1) * h0 + (1) * h1 + (2) * h2 + (1) * h3 + (-2) * h4 + (-1) * h5 + (1) * h6 + (-1) * h7
    · change x 1 = y 1
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h0 + (-1) * h1 + (-2) * h2 + (-1) * h3 + (1) * h5 + (-1) * h6 + (1) * h7
    · change x 2 = y 2
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h0 + (-1) * h1 + (-2) * h2 + (-1) * h3 + (2) * h4 + (-1) * h5 + (-1) * h6 + (1) * h7
    · change x 3 = y 3
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h0 + (-1) * h1 + (-2) * h2 + (1) * h3 + (1) * h5 + (-1) * h6 + (1) * h7
    · change x 4 = y 4
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (-1) * h0 + (-1) * h1 + (-2) * h2 + (-1) * h3 + (2) * h4 + (1) * h5 + (-1) * h6 + (1) * h7
    · change x 5 = y 5
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h0 + (-1) * h1 + (-2) * h2 + (-1) * h3 + (2) * h4 + (1) * h5 + (-1) * h6 + (-1) * h7
    · change x 6 = y 6
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h0 + (-1) * h1 + (-2) * h2 + (-1) * h3 + (2) * h4 + (1) * h5 + (-3) * h6 + (1) * h7
    · change x 7 = y 7
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h0 + (-3) * h1 + (-2) * h2 + (-1) * h3 + (2) * h4 + (1) * h5 + (-1) * h6 + (1) * h7

theorem linkD5A3_0 :
    Nat.card (stabilizer frameD5A3 []) = 64 * Nat.card (stabilizer frameD5A3 (0::[])) := by
  apply step frameD5A3 [] 0 [![-2,0,0,0,0,-2,0,0],
    ![-2,0,0,0,0,0,-2,0],
    ![-2,0,0,0,0,0,0,2],
    ![-1,-1,-1,-1,-1,1,1,-1],
    ![1,-1,-1,1,-1,1,1,-1],
    ![1,-1,-1,1,1,-1,1,-1],
    ![1,-1,-1,1,1,1,-1,-1],
    ![1,-1,-1,1,1,1,1,1]]
  decide +kernel

theorem linkD5A3_1 :
    Nat.card (stabilizer frameD5A3 [0]) = 15 * Nat.card (stabilizer frameD5A3 (1::[0])) := by
  apply step frameD5A3 [0] 1 [![-2,0,0,0,0,0,2,0],
    ![-2,0,0,0,0,2,0,0]]
  decide +kernel

theorem linkD5A3_2 :
    Nat.card (stabilizer frameD5A3 [1,0]) = 8 * Nat.card (stabilizer frameD5A3 (2::[1,0])) := by
  apply step frameD5A3 [1,0] 2 [![-1,-1,-1,-1,-1,1,-1,1]]
  decide +kernel

theorem linkD5A3_3 :
    Nat.card (stabilizer frameD5A3 [2,1,0]) = 6 * Nat.card (stabilizer frameD5A3 (3::[2,1,0])) := by
  apply step frameD5A3 [2,1,0] 3 [![0,-2,2,0,0,0,0,0],
    ![0,0,-2,2,0,0,0,0],
    ![0,0,2,-2,0,0,0,0]]
  decide +kernel

theorem linkD5A3_4 :
    Nat.card (stabilizer frameD5A3 [3,2,1,0]) = 1 * Nat.card (stabilizer frameD5A3 (4::[3,2,1,0])) := by
  apply step frameD5A3 [3,2,1,0] 4 []
  decide +kernel

theorem linkD5A3_5 :
    Nat.card (stabilizer frameD5A3 [4,3,2,1,0]) = 1 * Nat.card (stabilizer frameD5A3 (5::[4,3,2,1,0])) := by
  apply step frameD5A3 [4,3,2,1,0] 5 []
  decide +kernel

theorem linkD5A3_6 :
    Nat.card (stabilizer frameD5A3 [5,4,3,2,1,0]) = 1 * Nat.card (stabilizer frameD5A3 (6::[5,4,3,2,1,0])) := by
  apply step frameD5A3 [5,4,3,2,1,0] 6 []
  decide +kernel

theorem linkD5A3_7 :
    Nat.card (stabilizer frameD5A3 [6,5,4,3,2,1,0]) = 1 * Nat.card (stabilizer frameD5A3 (7::[6,5,4,3,2,1,0])) := by
  apply step frameD5A3 [6,5,4,3,2,1,0] 7 []
  decide +kernel

theorem orderD5A3 : Nat.card (regularGroup frameD5A3.w frameD5A3.m) = 46080 := by
  rw [start frameD5A3, linkD5A3_0, linkD5A3_1, linkD5A3_2, linkD5A3_3, linkD5A3_4, linkD5A3_5, linkD5A3_6, linkD5A3_7, last]

end SerreConjectureIITrialityAndExceptional.E8
