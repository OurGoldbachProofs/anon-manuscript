import SerreConjectureIITrialityAndExceptional.SctComposition

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Okubo

variable {K : Type} [Field K]
variable (w : K)

abbrev Space (K : Type) := Fin 8 → K
abbrev Mat (K : Type) := Matrix (Fin 3) (Fin 3) K

def mat (x : Space K) : Mat K :=
  !![x 0, x 1, x 2; x 3, x 4, x 5; x 6, x 7, -x 0 - x 4]

def coords (A : Mat K) : Space K :=
  ![A 0 0, A 0 1, A 0 2, A 1 0, A 1 1, A 1 2, A 2 0, A 2 1]

theorem dimension : Module.finrank K (Space K) = 8 := by simp [Space]

theorem traceless (x : Space K) : (mat x).trace = 0 := by
  simp [mat, Matrix.trace, Fin.sum_univ_succ]

theorem coords_mat (x : Space K) : coords (mat x) = x := by
  funext i
  fin_cases i <;> simp [coords, mat]

theorem mat_coords (A : Mat K) (h : A.trace = 0) : mat (coords A) = A := by
  simp [Matrix.trace, Fin.sum_univ_succ] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, coords]
  linear_combination -h

def t (x y : Space K) : K :=
  x 0 * y 0 + x 1 * y 3 + x 2 * y 6 + x 3 * y 1 + x 4 * y 4 + x 5 * y 7 +
  x 6 * y 2 + x 7 * y 5 + (x 0 + x 4) * (y 0 + y 4)

theorem trace_pair (x y : Space K) : (mat x * mat y).trace = t x y := by
  simp [mat, Matrix.trace, Fin.sum_univ_succ, t]
  ring

def norm (x : Space K) : K := t x x / 6

def polar (x y : Space K) : K := t x y / 3

def raw (x y : Space K) : Space K :=
  coords ((1 - w) • (mat x * mat y) + (2 + w) • (mat y * mat x) - t x y • (1 : Mat K))

def mul (x y : Space K) : Space K := (3 : K)⁻¹ • raw w x y

theorem formula (x y : Space K) :
    mat (mul w x y) = ((1 - w) / 3) • (mat x * mat y) +
    ((2 + w) / 3) • (mat y * mat x) - ((mat x * mat y).trace / 3) • (1 : Mat K) := by
  rw [trace_pair]
  have h : ∀ (a : K) (v : Space K), mat (a • v) = a • mat v := by
    intro a v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat]
    ring
  unfold mul raw
  rw [h, mat_coords, smul_sub, smul_add, smul_smul, smul_smul, smul_smul,
    div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul]
  rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_mul_comm (mat y), trace_pair, Matrix.trace_one]
  simp
  ring

theorem parameters [NeZero (3 : K)] (h : w ^ 2 + w + 1 = 0) :
    (1 - w) / 3 + (2 + w) / 3 = 1 ∧ (1 - w) / 3 * ((2 + w) / 3) = 1 / 3 := by
  constructor
  · field_simp
    ring
  · field_simp
    linear_combination -h

end SerreConjectureIITrialityAndExceptional.Okubo
