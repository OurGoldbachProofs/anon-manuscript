import SerreConjectureIITrialityAndExceptional.SctRootPairing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace SerreConjectureIITrialityAndExceptional.E8

def simple : Fin 8 → Vec :=
  ![![1,-1,-1,-1,-1,-1,-1,1],
    ![2,2,0,0,0,0,0,0],
    ![-2,2,0,0,0,0,0,0],
    ![0,-2,2,0,0,0,0,0],
    ![0,0,-2,2,0,0,0,0],
    ![0,0,0,-2,2,0,0,0],
    ![0,0,0,0,-2,2,0,0],
    ![0,0,0,0,0,-2,2,0]]

def affine : Vec := ![0,0,0,0,0,0,-2,-2]

def marks : Vec := ![2,3,4,6,5,4,3,2]

def coefficients (x : Vec) : Vec :=
  ![((4) * x 7) / 4,
    (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + (5) * x 7) / 4,
    ((-1) * x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + (7) * x 7) / 4,
    ((2) * x 2 + (2) * x 3 + (2) * x 4 + (2) * x 5 + (2) * x 6 + (10) * x 7) / 4,
    ((2) * x 3 + (2) * x 4 + (2) * x 5 + (2) * x 6 + (8) * x 7) / 4,
    ((2) * x 4 + (2) * x 5 + (2) * x 6 + (6) * x 7) / 4,
    ((2) * x 5 + (2) * x 6 + (4) * x 7) / 4,
    ((2) * x 6 + (2) * x 7) / 4]

def reconstruct (u : Vec) : Vec :=
  ![(u 0 + (2) * u 1 + (-2) * u 2),
    ((-1) * u 0 + (2) * u 1 + (2) * u 2 + (-2) * u 3),
    ((-1) * u 0 + (2) * u 3 + (-2) * u 4),
    ((-1) * u 0 + (2) * u 4 + (-2) * u 5),
    ((-1) * u 0 + (2) * u 5 + (-2) * u 6),
    ((-1) * u 0 + (2) * u 6 + (-2) * u 7),
    ((-1) * u 0 + (2) * u 7),
    (u 0)]

theorem highest : reconstruct marks = -affine := by
  funext i
  fin_cases i <;> decide

theorem coordinates (u : Vec) : coefficients (reconstruct u) = u := by
  funext i
  fin_cases i <;> simp [coefficients,reconstruct] <;> omega

theorem span (u : Vec) (i : Fin 8) :
    reconstruct u i = ∑ j, u j * simple j i := by
  fin_cases i <;> simp [reconstruct, simple, Fin.sum_univ_succ] <;> ring

theorem independent : Function.Injective reconstruct :=
  Function.LeftInverse.injective coordinates

def gram : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => dot (simple i) (simple j) / 4

theorem cartan : gram = CartanMatrix.E 8 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem unimodular : gram.det = 1 := by rw [cartan, CartanMatrix.E₈_det]

theorem simpleRoots (i : Fin 8) : IsRoot (simple i) := by
  unfold IsRoot valid
  fin_cases i <;> decide

end SerreConjectureIITrialityAndExceptional.E8
