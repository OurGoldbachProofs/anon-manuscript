module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Two

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdf

/-- Pfaffian of two hyperbolic planes with a single linked parameter. -/
def linked {K : Type} [Field K] (x : K) := x*(1+x)

theorem linked_zero (x : ZMod 2) : linked x = 0 := by
  revert x
  decide

noncomputable def indeterminate (K : Type) [Field K] : LaurentSeries K :=
  HahnSeries.single 1 1

theorem linked_laurent (K : Type) [Field K] :
    linked (indeterminate K) ≠ 0 := by
  have a : indeterminate K ≠ 0 := by
    intro h
    have e := congrArg (fun u : LaurentSeries K => u.coeff 1) h
    simp [indeterminate] at e
  have b : 1 + indeterminate K ≠ 0 := by
    intro h
    have e := congrArg (fun u : LaurentSeries K => u.coeff 1) h
    simp [indeterminate,HahnSeries.coeff_one] at e
  exact mul_ne_zero a b

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type} [Field K]
theorem base_change (e : ZMod 2 →+* K) (A : Matrix I I (ZMod 2)) :
    (e.mapMatrix A).det ≠ 0 ↔ A.det ≠ 0 := by
  rw [← RingHom.map_det]
  exact (map_ne_zero_iff e e.injective)

/-- One pinned class and one pair in the quotient by boundaries. -/
def column (_a b c _x y z : ZMod 2) := b*z + c*y

theorem terminal_column (a b c : ZMod 2) :
    (∀ x y z, column a b c x y z = 0) ↔ b=0 ∧ c=0 := by
  constructor
  · intro h
    exact ⟨by simpa [column] using h 0 0 1,by simpa [column] using h 0 1 0⟩
  rintro ⟨rfl,rfl⟩ _ _ _
  simp [column]

end Qdf
