module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Mixed
open Finset Matrix


variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]

def step (A : Matrix V V ℂ) (F : Matrix V V ℂ → ℂ) (M : Matrix V V ℂ) :=
  F M - deriv (fun t : ℂ => F (M + t • A)) 0

def mixed (l : List (Matrix V V ℂ)) : Matrix V V ℂ → ℂ := l.foldr step Matrix.det

def mean (w : Ω → ℂ) (v : Ω → V → ℂ) : Matrix V V ℂ :=
  ∑ i, w i • vecMulVec (v i) (star (v i))

def expect (w : Ω → ℂ) (v : Ω → V → ℂ) (F : Matrix V V ℂ → ℂ) (M : Matrix V V ℂ) :=
  ∑ i, w i * F (M - vecMulVec (v i) (star (v i)))

theorem mixed_nil : mixed ([] : List (Matrix V V ℂ)) = Matrix.det := rfl

theorem mixed_cons (A : Matrix V V ℂ) (l : List (Matrix V V ℂ)) :
    mixed (A :: l) = step A (mixed l) := rfl

end InterlacingAndEntropy.Mixed
