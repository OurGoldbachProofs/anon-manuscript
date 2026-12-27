import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type}

def Binary (M : Matrix X Y ℝ) : Prop := ∀ x y, M x y = 0 ∨ M x y = 1

noncomputable def bit (a : Set X) (x : X) : ℝ :=
  Set.indicator a (fun _ => (1 : ℝ)) x

noncomputable def tile (a : Set X) (b : Set Y) : Matrix X Y ℝ :=
  Matrix.of fun x y => bit a x * bit b y

theorem bit_of_mem {a : Set X} {x : X} (h : x ∈ a) : bit a x = 1 :=
  Set.indicator_of_mem h _

theorem bit_of_notMem {a : Set X} {x : X} (h : x ∉ a) : bit a x = 0 :=
  Set.indicator_of_notMem h _

theorem tile_apply (a : Set X) (b : Set Y) (x : X) (y : Y) :
    tile a b x y = bit a x * bit b y := rfl

end LogRankSignedRectangleAndTensorSystems
