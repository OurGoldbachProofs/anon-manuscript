import SerreConjectureIITrialityAndExceptional.SctOrbitSize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace SerreConjectureIITrialityAndExceptional.E8

def vectorsE7A1 : Fin 8 → Vec :=
  ![![-2,0,0,0,0,0,-2,0],
    ![-1,-1,-1,-1,-1,1,1,-1],
    ![-1,-1,1,1,1,-1,1,-1],
    ![0,0,-2,0,0,-2,0,0],
    ![-2,0,0,-2,0,0,0,0],
    ![-2,-2,0,0,0,0,0,0],
    ![-2,0,-2,0,0,0,0,0],
    ![-2,0,0,0,-2,0,0,0]]

def frameE7A1 : Frame where
  v := vectorsE7A1
  w := ![0,0,0,0,0,0,2,2]
  m := 8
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
    simp [vectorsE7A1] at h0 h1 h2 h3 h4 h5 h6 h7
    funext i
    fin_cases i
    · change x 0 = y 0
      apply mul_left_cancel₀ (show (8 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h1 + (-1) * h2 + (1) * h3 + (-1) * h4 + (-2) * h6 + (-1) * h7
    · change x 1 = y 1
      apply mul_left_cancel₀ (show (8 : ℤ) ≠ 0 by decide)
      linear_combination (-1) * h1 + (1) * h2 + (-1) * h3 + (1) * h4 + (-4) * h5 + (2) * h6 + (1) * h7
    · change x 2 = y 2
      apply mul_left_cancel₀ (show (8 : ℤ) ≠ 0 by decide)
      linear_combination (-1) * h1 + (1) * h2 + (-1) * h3 + (1) * h4 + (-2) * h6 + (1) * h7
    · change x 3 = y 3
      apply mul_left_cancel₀ (show (8 : ℤ) ≠ 0 by decide)
      linear_combination (-1) * h1 + (1) * h2 + (-1) * h3 + (-3) * h4 + (2) * h6 + (1) * h7
    · change x 4 = y 4
      apply mul_left_cancel₀ (show (8 : ℤ) ≠ 0 by decide)
      linear_combination (-1) * h1 + (1) * h2 + (-1) * h3 + (1) * h4 + (2) * h6 + (-3) * h7
    · change x 5 = y 5
      apply mul_left_cancel₀ (show (8 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h1 + (-1) * h2 + (-3) * h3 + (-1) * h4 + (2) * h6 + (-1) * h7
    · change x 6 = y 6
      apply mul_left_cancel₀ (show (8 : ℤ) ≠ 0 by decide)
      linear_combination (-4) * h0 + (-1) * h1 + (1) * h2 + (-1) * h3 + (1) * h4 + (2) * h6 + (1) * h7
    · change x 7 = y 7
      apply mul_left_cancel₀ (show (8 : ℤ) ≠ 0 by decide)
      linear_combination (-4) * h0 + (-5) * h1 + (-3) * h2 + (-1) * h3 + (1) * h4 + (4) * h5 + (2) * h6 + (1) * h7

theorem linkE7A1_0 :
    Nat.card (stabilizer frameE7A1 []) = 112 * Nat.card (stabilizer frameE7A1 (0::[])) := by
  apply step frameE7A1 [] 0 [![-2,0,0,0,0,0,0,2],
    ![-2,0,0,0,0,0,0,-2],
    ![-2,0,0,0,0,0,2,0],
    ![0,-2,0,0,0,0,-2,0],
    ![2,0,0,0,0,0,-2,0],
    ![2,0,0,0,0,0,0,2]]
  decide +kernel

theorem linkE7A1_1 :
    Nat.card (stabilizer frameE7A1 [0]) = 72 * Nat.card (stabilizer frameE7A1 (1::[0])) := by
  apply step frameE7A1 [0] 1 [![-1,-1,-1,-1,1,-1,1,-1],
    ![0,0,0,0,-2,2,0,0],
    ![0,0,0,0,2,-2,0,0],
    ![1,1,1,1,-1,1,-1,1],
    ![-1,-1,-1,1,-1,-1,1,-1],
    ![-1,-1,1,-1,1,1,1,-1],
    ![0,0,-2,-2,0,0,0,0]]
  decide +kernel

theorem linkE7A1_2 :
    Nat.card (stabilizer frameE7A1 [1,0]) = 30 * Nat.card (stabilizer frameE7A1 (2::[1,0])) := by
  apply step frameE7A1 [1,0] 2 [![-1,1,-1,1,1,-1,1,-1],
    ![-1,1,1,-1,1,-1,1,-1],
    ![-1,1,1,1,-1,-1,1,-1],
    ![-1,1,1,1,1,1,1,-1],
    ![0,-2,0,0,0,-2,0,0],
    ![1,-1,-1,-1,-1,-1,-1,1]]
  decide +kernel

theorem linkE7A1_3 :
    Nat.card (stabilizer frameE7A1 [2,1,0]) = 12 * Nat.card (stabilizer frameE7A1 (3::[2,1,0])) := by
  apply step frameE7A1 [2,1,0] 3 [![0,0,-2,0,2,0,0,0],
    ![0,0,-2,2,0,0,0,0],
    ![0,0,0,-2,0,-2,0,0],
    ![0,0,2,-2,0,0,0,0]]
  decide +kernel

theorem linkE7A1_4 :
    Nat.card (stabilizer frameE7A1 [3,2,1,0]) = 2 * Nat.card (stabilizer frameE7A1 (4::[3,2,1,0])) := by
  apply step frameE7A1 [3,2,1,0] 4 []
  decide +kernel

theorem linkE7A1_5 :
    Nat.card (stabilizer frameE7A1 [4,3,2,1,0]) = 1 * Nat.card (stabilizer frameE7A1 (5::[4,3,2,1,0])) := by
  apply step frameE7A1 [4,3,2,1,0] 5 []
  decide +kernel

theorem linkE7A1_6 :
    Nat.card (stabilizer frameE7A1 [5,4,3,2,1,0]) = 1 * Nat.card (stabilizer frameE7A1 (6::[5,4,3,2,1,0])) := by
  apply step frameE7A1 [5,4,3,2,1,0] 6 []
  decide +kernel

theorem linkE7A1_7 :
    Nat.card (stabilizer frameE7A1 [6,5,4,3,2,1,0]) = 1 * Nat.card (stabilizer frameE7A1 (7::[6,5,4,3,2,1,0])) := by
  apply step frameE7A1 [6,5,4,3,2,1,0] 7 []
  decide +kernel

theorem orderE7A1 : Nat.card (regularGroup frameE7A1.w frameE7A1.m) = 5806080 := by
  rw [start frameE7A1, linkE7A1_0, linkE7A1_1, linkE7A1_2, linkE7A1_3, linkE7A1_4, linkE7A1_5, linkE7A1_6, linkE7A1_7, last]

end SerreConjectureIITrialityAndExceptional.E8
