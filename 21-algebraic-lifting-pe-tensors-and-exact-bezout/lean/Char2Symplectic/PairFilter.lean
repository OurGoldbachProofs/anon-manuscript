import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Hermitian

/-- The additional determinant terms at a pair with independent diagonal
entries and a conjugate pair of off-diagonal entries. -/
def mixed {R : Type*} [CommRing R] (D : Matrix (Fin 2) (Fin 2) R)
    (x y z w : R) :=
  x * D 1 1 + y * D 0 0 - z * D 1 0 - w * D 0 1

theorem pair_expansion {R : Type*} [CommRing R] (D : Matrix (Fin 2) (Fin 2) R)
    (x y z w : R) :
    (D + !![x,z;w,y]).det = D.det + x*y - z*w + mixed D x y z w := by
  simp [mixed, Matrix.det_fin_two]
  ring

/-- The four Hermitian tests span the scalar matrix space even after
base change to a commutative algebra. -/
theorem scalarBarrier {R : Type*} [CommRing R] (D : Matrix (Fin 2) (Fin 2) R)
    {z w : R} (hw : IsUnit (z-w))
    (a : mixed D 1 0 0 0 = 0) (b : mixed D 0 1 0 0 = 0)
    (c : mixed D 0 0 1 1 = 0) (d : mixed D 0 0 z w = 0) : D = 0 := by
  simp [mixed] at a b c d
  have h : D 1 0 = 0 := by
    apply hw.mul_right_cancel
    rw [zero_mul]
    linear_combination w * c - d
  rw [h] at c
  have f : D 0 1 = 0 := by simpa using c
  ext i j
  fin_cases i <;> fin_cases j <;> exact (by first | exact a | exact b | exact f | exact h)

theorem supportBarrier {K : Type*} [Field K] (D : Matrix (Fin 2) (Fin 2) K)
    {z w : K} (hw : z ≠ w)
    (a : mixed D 1 0 0 0 = 0) (b : mixed D 0 1 0 0 = 0)
    (c : mixed D 1 1 1 1 = 0) (d : mixed D 1 (z*w) z w = 0) :
    D.det = 0 := by
  have hz : D = 0 := by
    apply scalarBarrier D (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hw)) a b
    · unfold mixed at *
      linear_combination c - a - b
    · unfold mixed at *
      linear_combination d - a - z*w*b
  rw [hz, Matrix.det_zero]

end Char2Symplectic.Hermitian
