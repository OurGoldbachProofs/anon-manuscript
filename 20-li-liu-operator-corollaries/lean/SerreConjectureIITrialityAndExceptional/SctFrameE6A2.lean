import SerreConjectureIITrialityAndExceptional.SctOrbitSize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace SerreConjectureIITrialityAndExceptional.E8

def vectorsE6A2 : Fin 8 → Vec :=
  ![![-2,0,0,0,0,-2,0,0],
    ![-2,0,0,0,0,0,0,-2],
    ![0,-2,-2,0,0,0,0,0],
    ![0,-2,0,-2,0,0,0,0],
    ![-2,-2,0,0,0,0,0,0],
    ![-2,0,-2,0,0,0,0,0],
    ![-2,0,0,0,0,0,-2,0],
    ![-1,-1,-1,-1,-1,-1,-1,-1]]

def frameE6A2 : Frame where
  v := vectorsE6A2
  w := ![0,0,0,0,0,2,2,4]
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
    simp [vectorsE6A2] at h0 h1 h2 h3 h4 h5 h6 h7
    funext i
    fin_cases i
    · change x 0 = y 0
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h2 + (-1) * h4 + (-1) * h5
    · change x 1 = y 1
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (-1) * h2 + (-1) * h4 + (1) * h5
    · change x 2 = y 2
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (-1) * h2 + (1) * h4 + (-1) * h5
    · change x 3 = y 3
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h2 + (-2) * h3 + (1) * h4 + (-1) * h5
    · change x 4 = y 4
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (2) * h0 + (2) * h1 + (3) * h2 + (2) * h3 + (-3) * h4 + (-1) * h5 + (2) * h6 + (-4) * h7
    · change x 5 = y 5
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (-2) * h0 + (-1) * h2 + (1) * h4 + (1) * h5
    · change x 6 = y 6
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (-1) * h2 + (1) * h4 + (1) * h5 + (-2) * h6
    · change x 7 = y 7
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (-2) * h1 + (-1) * h2 + (1) * h4 + (1) * h5

theorem linkE6A2_0 :
    Nat.card (stabilizer frameE6A2 []) = 81 * Nat.card (stabilizer frameE6A2 (0::[])) := by
  apply step frameE6A2 [] 0 [![-2,0,0,0,0,0,-2,0],
    ![-2,0,0,0,0,0,0,2],
    ![-1,-1,-1,-1,1,-1,1,-1],
    ![0,0,0,0,0,0,2,-2],
    ![0,0,0,0,0,2,0,-2],
    ![0,0,0,0,0,2,2,0],
    ![0,-2,0,0,0,-2,0,0],
    ![2,0,0,0,0,-2,0,0]]
  decide +kernel

theorem linkE6A2_1 :
    Nat.card (stabilizer frameE6A2 [0]) = 20 * Nat.card (stabilizer frameE6A2 (1::[0])) := by
  apply step frameE6A2 [0] 1 [![-2,0,0,0,0,0,2,0],
    ![-1,-1,-1,-1,-1,-1,-1,-1],
    ![-1,-1,-1,-1,-1,-1,1,1]]
  decide +kernel

theorem linkE6A2_2 :
    Nat.card (stabilizer frameE6A2 [1,0]) = 24 * Nat.card (stabilizer frameE6A2 (2::[1,0])) := by
  apply step frameE6A2 [1,0] 2 [![0,-2,0,-2,0,0,0,0],
    ![0,0,-2,2,0,0,0,0],
    ![0,0,2,-2,0,0,0,0],
    ![0,2,0,2,0,0,0,0]]
  decide +kernel

theorem linkE6A2_3 :
    Nat.card (stabilizer frameE6A2 [2,1,0]) = 8 * Nat.card (stabilizer frameE6A2 (3::[2,1,0])) := by
  apply step frameE6A2 [2,1,0] 3 [![0,-2,0,0,-2,0,0,0],
    ![0,-2,0,0,2,0,0,0],
    ![0,-2,0,2,0,0,0,0]]
  decide +kernel

theorem linkE6A2_4 :
    Nat.card (stabilizer frameE6A2 [3,2,1,0]) = 1 * Nat.card (stabilizer frameE6A2 (4::[3,2,1,0])) := by
  apply step frameE6A2 [3,2,1,0] 4 []
  decide +kernel

theorem linkE6A2_5 :
    Nat.card (stabilizer frameE6A2 [4,3,2,1,0]) = 1 * Nat.card (stabilizer frameE6A2 (5::[4,3,2,1,0])) := by
  apply step frameE6A2 [4,3,2,1,0] 5 []
  decide +kernel

theorem linkE6A2_6 :
    Nat.card (stabilizer frameE6A2 [5,4,3,2,1,0]) = 1 * Nat.card (stabilizer frameE6A2 (6::[5,4,3,2,1,0])) := by
  apply step frameE6A2 [5,4,3,2,1,0] 6 []
  decide +kernel

theorem linkE6A2_7 :
    Nat.card (stabilizer frameE6A2 [6,5,4,3,2,1,0]) = 1 * Nat.card (stabilizer frameE6A2 (7::[6,5,4,3,2,1,0])) := by
  apply step frameE6A2 [6,5,4,3,2,1,0] 7 []
  decide +kernel

theorem orderE6A2 : Nat.card (regularGroup frameE6A2.w frameE6A2.m) = 311040 := by
  rw [start frameE6A2, linkE6A2_0, linkE6A2_1, linkE6A2_2, linkE6A2_3, linkE6A2_4, linkE6A2_5, linkE6A2_6, linkE6A2_7, last]

end SerreConjectureIITrialityAndExceptional.E8
