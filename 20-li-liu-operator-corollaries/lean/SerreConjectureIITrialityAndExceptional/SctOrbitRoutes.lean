import SerreConjectureIITrialityAndExceptional.SctOrbitSize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace SerreConjectureIITrialityAndExceptional.E8

def vectorsE8 : Fin 8 → Vec :=
  ![![1,-1,-1,-1,-1,-1,-1,1],
    ![2,2,0,0,0,0,0,0],
    ![-2,2,0,0,0,0,0,0],
    ![0,-2,2,0,0,0,0,0],
    ![0,0,-2,2,0,0,0,0],
    ![0,0,0,-2,2,0,0,0],
    ![0,0,0,0,-2,2,0,0],
    ![0,0,0,0,0,-2,2,0]]

def frameE8 : Frame where
  v := vectorsE8
  w := ![0,0,0,0,0,0,0,0]
  m := 1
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
    simp [vectorsE8] at h0 h1 h2 h3 h4 h5 h6 h7
    funext i
    fin_cases i
    · change x 0 = y 0
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h1 + (-1) * h2
    · change x 1 = y 1
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h1 + (1) * h2
    · change x 2 = y 2
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h1 + (1) * h2 + (2) * h3
    · change x 3 = y 3
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h1 + (1) * h2 + (2) * h3 + (2) * h4
    · change x 4 = y 4
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h1 + (1) * h2 + (2) * h3 + (2) * h4 + (2) * h5
    · change x 5 = y 5
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h1 + (1) * h2 + (2) * h3 + (2) * h4 + (2) * h5 + (2) * h6
    · change x 6 = y 6
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (1) * h1 + (1) * h2 + (2) * h3 + (2) * h4 + (2) * h5 + (2) * h6 + (2) * h7
    · change x 7 = y 7
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination (4) * h0 + (5) * h1 + (7) * h2 + (10) * h3 + (8) * h4 + (6) * h5 + (4) * h6 + (2) * h7

theorem linkE8_0 :
    Nat.card (stabilizer frameE8 []) = 240 * Nat.card (stabilizer frameE8 (0::[])) := by
  apply step frameE8 [] 0 [![-1,-1,-1,-1,-1,-1,-1,-1],
    ![-2,0,0,0,0,0,0,-2],
    ![-1,1,1,1,1,1,1,-1],
    ![1,1,1,1,1,1,1,1],
    ![-2,-2,0,0,0,0,0,0],
    ![-1,1,-1,-1,-1,-1,1,-1],
    ![0,0,0,0,0,0,-2,-2],
    ![-2,0,-2,0,0,0,0,0],
    ![-2,0,2,0,0,0,0,0],
    ![0,-2,0,0,0,0,0,-2],
    ![-2,0,0,-2,0,0,0,0],
    ![-2,0,0,0,-2,0,0,0],
    ![-2,0,0,0,0,-2,0,0]]
  decide +kernel

theorem linkE8_1 :
    Nat.card (stabilizer frameE8 [0]) = 126 * Nat.card (stabilizer frameE8 (1::[0])) := by
  apply step frameE8 [0] 1 [![0,2,-2,0,0,0,0,0],
    ![-2,0,-2,0,0,0,0,0],
    ![-2,-2,0,0,0,0,0,0],
    ![0,-2,2,0,0,0,0,0],
    ![-2,0,0,-2,0,0,0,0],
    ![-1,-1,-1,1,-1,-1,1,-1],
    ![-1,-1,-1,1,1,1,-1,1],
    ![-2,0,0,0,-2,0,0,0],
    ![-1,-1,-1,-1,1,-1,1,-1],
    ![-2,0,0,0,0,0,-2,0],
    ![-2,0,0,0,0,0,0,2]]
  decide +kernel

theorem linkE8_2 :
    Nat.card (stabilizer frameE8 [1,0]) = 32 * Nat.card (stabilizer frameE8 (2::[1,0])) := by
  apply step frameE8 [1,0] 2 [![-1,1,-1,-1,1,1,1,-1],
    ![-1,1,1,1,-1,-1,1,-1],
    ![0,0,0,0,2,2,0,0]]
  decide +kernel

theorem linkE8_3 :
    Nat.card (stabilizer frameE8 [2,1,0]) = 6 * Nat.card (stabilizer frameE8 (3::[2,1,0])) := by
  apply step frameE8 [2,1,0] 3 []
  decide +kernel

theorem linkE8_4 :
    Nat.card (stabilizer frameE8 [3,2,1,0]) = 5 * Nat.card (stabilizer frameE8 (4::[3,2,1,0])) := by
  apply step frameE8 [3,2,1,0] 4 []
  decide +kernel

theorem linkE8_5 :
    Nat.card (stabilizer frameE8 [4,3,2,1,0]) = 4 * Nat.card (stabilizer frameE8 (5::[4,3,2,1,0])) := by
  apply step frameE8 [4,3,2,1,0] 5 []
  decide +kernel

theorem linkE8_6 :
    Nat.card (stabilizer frameE8 [5,4,3,2,1,0]) = 3 * Nat.card (stabilizer frameE8 (6::[5,4,3,2,1,0])) := by
  apply step frameE8 [5,4,3,2,1,0] 6 []
  decide +kernel

theorem linkE8_7 :
    Nat.card (stabilizer frameE8 [6,5,4,3,2,1,0]) = 2 * Nat.card (stabilizer frameE8 (7::[6,5,4,3,2,1,0])) := by
  apply step frameE8 [6,5,4,3,2,1,0] 7 []
  decide +kernel

theorem orderE8 : Nat.card (regularGroup frameE8.w frameE8.m) = 696729600 := by
  rw [start frameE8, linkE8_0, linkE8_1, linkE8_2, linkE8_3, linkE8_4, linkE8_5, linkE8_6, linkE8_7, last]

theorem order : Nat.card weyl = 696729600 := by
  rw [← allGroup]
  have g : frameE8.w = 0 := by funext i; fin_cases i <;> decide
  simpa only [g, show frameE8.m = 1 by rfl] using orderE8

end SerreConjectureIITrialityAndExceptional.E8
