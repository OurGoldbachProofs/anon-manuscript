import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def frame : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = j then 0 else 1

def border (u : ι → ℝ) : Matrix (Fin 2) ι ℝ :=
  Matrix.of fun i j => if i = 0 then 1 else u j

def distances (G : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => G i i + G j j - 2 * G i j

def cayley (u : ι → ℝ) (D : Matrix ι ι ℝ) :=
  Matrix.fromBlocks frame (border u) (border u).transpose D

/-- The two extra indices are the border of ones and the anchor. -/
theorem cayley_det (G : Matrix ι ι ℝ) :
    (cayley (fun i => G i i) (distances G)).det =
      -((-2:ℝ) ^ Fintype.card ι * G.det) := by
  have hh : frame * frame = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_two,frame,Matrix.one_apply]
  let : Invertible frame := ⟨frame,hh,hh⟩
  have hi : ⅟frame = frame := rfl
  let B := border (fun i => G i i)
  have h : distances G - B.transpose * frame * B = (-2:ℝ) • G := by
    ext i j
    norm_num [B,Matrix.mul_apply,Fin.sum_univ_two,frame,border,distances,Function.swap]
  have hdet : frame.det = -1 := by norm_num [Matrix.det_fin_two,frame]
  unfold cayley
  rw [Matrix.det_fromBlocks₁₁,hi,hdet,h,Matrix.det_smul,neg_one_mul]

theorem cayley_vanish (G : Matrix ι ι ℝ) :
    (cayley (fun i => G i i) (distances G)).det = 0 ↔ G.det = 0 := by
  rw [cayley_det,neg_eq_zero,mul_eq_zero]
  simp

end KneserPoulsenHigherLiftSystems
