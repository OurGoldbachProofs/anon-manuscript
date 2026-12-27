import SerreConjectureIITrialityAndExceptional.SctCubic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Tits

variable {K : Type} [Field K]

abbrev M (K : Type) := Matrix (Fin 3) (Fin 3) K

theorem dimension : Module.finrank K (J (M K)) = 27 := by
  simp [J, M, Module.finrank_prod, Module.finrank_matrix]

theorem mix (r : K) (x p : M K) :
    Matrix.adjugate (r • x.adjugate - p) =
    (r ^ 2 * x.det) • x + p.adjugate + r • (x * p * x) - (r * (x*p).trace) • x := by
  rw [Matrix.adjugate_fin_three (r • _ - _), Matrix.adjugate_fin_three x,
    Matrix.adjugate_fin_three p, Matrix.det_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

def matrixCubic : Cubic K (M K) where
  N := Matrix.det
  adj := Matrix.adjugate
  tr := Matrix.traceLinearMap (Fin 3) K K
  degree := by change Matrix.trace (1 : M K) = 3; simp
  central := Matrix.trace_mul_comm
  reg := by
    intro x h
    ext i j
    have e : (x * Matrix.single j i 1).trace = 0 := h _
    simpa [Matrix.trace_mul_single] using e
  rev := Matrix.adjugate_mul_distrib
  mulL := Matrix.adjugate_mul
  mulR := Matrix.mul_adjugate
  mult := Matrix.det_mul
  normAdj := by intro x; rw [Matrix.det_adjugate]; simp
  hom := by intro r x; simp
  normal := Matrix.adjugate_one
  mixed := mix

end SerreConjectureIITrialityAndExceptional.Tits
