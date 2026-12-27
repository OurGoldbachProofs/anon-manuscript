import SerreConjectureIITrialityAndExceptional.SctOrbitSize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace SerreConjectureIITrialityAndExceptional.E8

def vectorsA4A4 : Fin 8 → Vec :=
  ![![-2,0,0,-2,0,0,0,0],
    ![-2,0,0,0,0,0,0,-2],
    ![-1,-1,-1,-1,-1,-1,1,1],
    ![-1,-1,1,-1,-1,1,-1,-1],
    ![-2,-2,0,0,0,0,0,0],
    ![-2,0,-2,0,0,0,0,0],
    ![-2,0,0,0,-2,0,0,0],
    ![-2,0,0,0,0,-2,0,0]]

def frameA4A4 : Frame where
  v := vectorsA4A4
  w := ![0,0,0,2,2,2,2,8]
  m := 20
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
    simp [vectorsA4A4] at h0 h1 h2 h3 h4 h5 h6 h7
    funext i
    fin_cases i
    · change x 0 = y 0
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (-1) * h0 + (1) * h2 + (1) * h3 + (-1) * h4 + (-1) * h6
    · change x 1 = y 1
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h0 + (-1) * h2 + (-1) * h3 + (-1) * h4 + (1) * h6
    · change x 2 = y 2
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h0 + (-1) * h2 + (-1) * h3 + (1) * h4 + (-2) * h5 + (1) * h6
    · change x 3 = y 3
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (-1) * h0 + (-1) * h2 + (-1) * h3 + (1) * h4 + (1) * h6
    · change x 4 = y 4
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h0 + (-1) * h2 + (-1) * h3 + (1) * h4 + (-1) * h6
    · change x 5 = y 5
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h0 + (-1) * h2 + (-1) * h3 + (1) * h4 + (1) * h6 + (-2) * h7
    · change x 6 = y 6
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h0 + (2) * h1 + (1) * h2 + (-3) * h3 + (1) * h4 + (-2) * h5 + (1) * h6 + (-2) * h7
    · change x 7 = y 7
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h0 + (-2) * h1 + (-1) * h2 + (-1) * h3 + (1) * h4 + (1) * h6

theorem linkA4A4_0 :
    Nat.card (stabilizer frameA4A4 []) = 50 * Nat.card (stabilizer frameA4A4 (0::[])) := by
  apply step frameA4A4 [] 0 [![-2,0,0,0,-2,0,0,0],
    ![-2,0,0,0,0,-2,0,0],
    ![-2,0,0,0,0,0,-2,0],
    ![-2,0,0,0,0,0,0,2],
    ![-1,-1,1,-1,1,1,1,-1],
    ![1,-1,-1,-1,1,1,1,-1],
    ![1,1,1,-1,1,1,1,-1],
    ![2,0,0,-2,0,0,0,0]]
  decide +kernel

theorem linkA4A4_1 :
    Nat.card (stabilizer frameA4A4 [0]) = 12 * Nat.card (stabilizer frameA4A4 (1::[0])) := by
  apply step frameA4A4 [0] 1 [![-1,-1,-1,-1,-1,-1,-1,-1],
    ![-1,1,1,-1,-1,-1,-1,-1]]
  decide +kernel

theorem linkA4A4_2 :
    Nat.card (stabilizer frameA4A4 [1,0]) = 6 * Nat.card (stabilizer frameA4A4 (2::[1,0])) := by
  apply step frameA4A4 [1,0] 2 [![-1,1,1,-1,-1,-1,1,1]]
  decide +kernel

theorem linkA4A4_3 :
    Nat.card (stabilizer frameA4A4 [2,1,0]) = 4 * Nat.card (stabilizer frameA4A4 (3::[2,1,0])) := by
  apply step frameA4A4 [2,1,0] 3 [![-1,-1,1,-1,1,-1,-1,-1]]
  decide +kernel

theorem linkA4A4_4 :
    Nat.card (stabilizer frameA4A4 [3,2,1,0]) = 1 * Nat.card (stabilizer frameA4A4 (4::[3,2,1,0])) := by
  apply step frameA4A4 [3,2,1,0] 4 []
  decide +kernel

theorem linkA4A4_5 :
    Nat.card (stabilizer frameA4A4 [4,3,2,1,0]) = 1 * Nat.card (stabilizer frameA4A4 (5::[4,3,2,1,0])) := by
  apply step frameA4A4 [4,3,2,1,0] 5 []
  decide +kernel

theorem linkA4A4_6 :
    Nat.card (stabilizer frameA4A4 [5,4,3,2,1,0]) = 1 * Nat.card (stabilizer frameA4A4 (6::[5,4,3,2,1,0])) := by
  apply step frameA4A4 [5,4,3,2,1,0] 6 []
  decide +kernel

theorem linkA4A4_7 :
    Nat.card (stabilizer frameA4A4 [6,5,4,3,2,1,0]) = 1 * Nat.card (stabilizer frameA4A4 (7::[6,5,4,3,2,1,0])) := by
  apply step frameA4A4 [6,5,4,3,2,1,0] 7 []
  decide +kernel

theorem orderA4A4 : Nat.card (regularGroup frameA4A4.w frameA4A4.m) = 14400 := by
  rw [start frameA4A4, linkA4A4_0, linkA4A4_1, linkA4A4_2, linkA4A4_3, linkA4A4_4, linkA4A4_5, linkA4A4_6, linkA4A4_7, last]

end SerreConjectureIITrialityAndExceptional.E8
