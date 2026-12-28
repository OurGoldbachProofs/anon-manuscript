import ZariskiCancellationCharZeroDimThree.ZczPresentation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {R : Type*} [CommRing R]

/-- Gupta's equation with exponents 4 and 6. The variable order is x,y,z,t. -/
noncomputable def guptaEquation (k : Type*) [CommRing k] (m : ℕ) :
    MvPolynomial (Fin 4) k :=
  let x : Fin 4 → MvPolynomial (Fin 4) k := MvPolynomial.X
  x 0 ^ m * x 1 - (x 2 ^ 4 + x 3 + x 3 ^ 6)

theorem gupta_zero_iff {k : Type*} [CommRing k] [Algebra k R] (m : ℕ)
    (v : Fin 4 → R) :
    MvPolynomial.aeval v (guptaEquation k m) = 0 ↔
      v 0 ^ m * v 1 = v 2 ^ 4 + v 3 + v 3 ^ 6 := by
  simp only [guptaEquation, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, map_add,
    sub_eq_zero]

theorem gupta_tuple {B : Type*} (v : Fin 4 → B) : ![v 0, v 1, v 2, v 3] = v := by
  funext i
  fin_cases i <;> rfl

end ZariskiCancellationCharZeroDimThree
