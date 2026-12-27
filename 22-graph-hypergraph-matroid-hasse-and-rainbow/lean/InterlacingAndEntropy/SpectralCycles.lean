module

public import InterlacingAndEntropy.SpectralLift
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Tactic.FinCases

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Spectral
open Matrix Module Finset WithLp

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {A : Matrix V V ℝ}

open InterlacingAndEntropy.Matching
open SimpleGraph Polynomial

theorem cycle_regular (n : ℕ) : (cycleGraph (n+3)).IsRegularOfDegree 2 :=
  fun _ => cycleGraph_degree_three_le

set_option maxHeartbeats 1200000 in
theorem square_poly :
    ((cycleGraph 4).adjMatrix ℝ).charpoly = X^2 * (X-2) * (X+2) := by
  apply Polynomial.funext
  intro x
  rw [eval_charpoly]
  have h : Matrix.scalar _ x - (cycleGraph 4).adjMatrix ℝ =
      !![x,-1,0,-1; -1,x,-1,0; 0,-1,x,-1; -1,0,-1,x] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp +decide [adjMatrix_apply, Matrix.scalar_apply]
  rw [h, det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove]
  ring

set_option maxHeartbeats 2600000 in
theorem pentagon_poly :
    ((cycleGraph 5).adjMatrix ℝ).charpoly = (X-2) * (X^2 + X - 1)^2 := by
  apply Polynomial.funext
  intro x
  rw [eval_charpoly]
  have h : Matrix.scalar _ x - (cycleGraph 5).adjMatrix ℝ =
      !![x,-1,0,0,-1; -1,x,-1,0,0; 0,-1,x,-1,0; 0,0,-1,x,-1; -1,0,0,-1,x] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp +decide [adjMatrix_apply, Matrix.scalar_apply]
  rw [h, det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_succ_row_zero (n := 3), det_fin_three, Fin.succAbove]
  ring

def squareSwap (e : (cycleGraph 4).edgeSet) : Bool :=
  if e.val = s(0,3) then true else false

set_option maxHeartbeats 1200000 in
theorem square_signed_poly :
    (signed (R := ℝ) (cycleGraph 4) squareSwap).charpoly = (X^2 - 2)^2 := by
  apply Polynomial.funext
  intro x
  rw [eval_charpoly]
  have h : Matrix.scalar _ x - signed (R := ℝ) (cycleGraph 4) squareSwap =
      !![x,-1,0,1; -1,x,-1,0; 0,-1,x,-1; 1,0,-1,x] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp +decide [signed, squareSwap, Matrix.scalar_apply]
  rw [h, det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove]
  ring

theorem square_lift :
    (twoLift (cycleGraph 4) squareSwap).IsBipartite ∧
    (twoLift (cycleGraph 4) squareSwap).IsRegularOfDegree 2 ∧
    ((twoLift (cycleGraph 4) squareSwap).adjMatrix ℝ).charpoly =
      X^2 * (X-2) * (X+2) * (X^2-2)^2 ∧
    ∀ x ∈ spectrum ℝ (signed (R := ℝ) (cycleGraph 4) squareSwap), |x| ≤ 2 := by
  refine ⟨lift_bipartite _ _ (IsBipartite.cycleGraph_of_even ⟨2, rfl⟩),
    lift_regular _ _ (cycle_regular 1), ?_, ?_⟩
  · rw [lift_charpoly, square_poly, square_signed_poly]
  intro x hx
  rw [mem_spectrum_iff_isRoot_charpoly, square_signed_poly, IsRoot.def] at hx
  norm_num at hx
  rw [abs_le]
  constructor <;> nlinarith

end InterlacingAndEntropy.Spectral
