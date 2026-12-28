import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.Derivative

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

-- Differentiate a single column in the Leibniz expansion.
theorem algDerivativeDet (A : Matrix V V (Polynomial R)) :
    Polynomial.derivative A.det =
      ∑ j : V, (A.updateCol j (fun i => Polynomial.derivative (A i j))).det := by
  simp only [Matrix.det_apply', map_sum, Polynomial.derivative_mul,
    Polynomial.derivative_intCast, zero_mul, zero_add, Polynomial.derivative_prod_finset,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Finset.prod_erase_mul Finset.univ
    (fun i => A.updateCol j (fun k => Polynomial.derivative (A k j)) (σ i) i)
    (Finset.mem_univ j), Matrix.updateCol_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Matrix.updateCol_ne (Finset.mem_erase.mp hi).1]

theorem algCharmatrixColumn (A : Matrix V V R) (j : V) :
    (fun i => Polynomial.derivative (A.charmatrix i j)) = Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst i
    simp
  · rw [Matrix.charmatrix_apply_ne _ _ _ h, Pi.single_eq_of_ne h]
    simp

theorem algAdjugateDiag (A : Matrix V V R) (j : V) :
    A.adjugate j j = (A.updateCol j (Pi.single j 1)).det := by
  rw [← Matrix.det_transpose, ← Matrix.updateRow_transpose, ← Matrix.adjugate_apply,
    ← Matrix.adjugate_transpose, Matrix.transpose_apply]

theorem algDerivativeTraceAdjugate (A : Matrix V V R) :
    Polynomial.derivative A.charpoly = A.charmatrix.adjugate.trace := by
  simp only [Matrix.charpoly, algDerivativeDet, algCharmatrixColumn, Matrix.trace,
    Matrix.diag_apply, algAdjugateDiag]

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V R : Type*} [DecidableEq V] [CommRing R]

theorem algColumnBlocks (A : Matrix V V R) (j : V) :
    let e := Equiv.sumCompl (· = j)
    (A.updateCol j (Pi.single j 1)).submatrix e e =
      Matrix.fromBlocks (1 : Matrix {i // i = j} {i // i = j} R)
        (A.submatrix Subtype.val Subtype.val) 0
        (A.submatrix (fun a : {i // i ≠ j} => a.val) (fun a : {i // i ≠ j} => a.val)) := by
  intro e
  ext (a | a) (b | b)
  · have hab : a = b := Subtype.ext (a.property.trans b.property.symm)
    simp [e, b.property, hab]
  · simp [e, Matrix.updateCol_ne b.property]
  · simp [e, b.property, Pi.single_eq_of_ne a.property]
  · simp [e, Matrix.updateCol_ne b.property]

variable [Fintype V]

theorem algAdjugatePrincipal (A : Matrix V V R) (j : V) :
    A.adjugate j j =
      (A.submatrix (fun a : {i // i ≠ j} => a.val) (fun a : {i // i ≠ j} => a.val)).det := by
  rw [algAdjugateDiag, ← Matrix.det_submatrix_equiv_self (Equiv.sumCompl (· = j)),
    algColumnBlocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

theorem algCharmatrixPrincipal (A : Matrix V V R) (j : V) :
    A.charmatrix.submatrix (fun a : {i // i ≠ j} => a.val) (fun a : {i // i ≠ j} => a.val) =
      (A.submatrix (fun a : {i // i ≠ j} => a.val) (fun a : {i // i ≠ j} => a.val)).charmatrix := by
  ext i k
  by_cases h : i = k
  · subst k
    simp
  · simp [Matrix.charmatrix_apply_ne, h, show i.val ≠ k.val from fun e => h (Subtype.ext e)]

theorem algCharpolyDerivative (A : Matrix V V R) :
    Polynomial.derivative A.charpoly =
      ∑ j : V, (A.submatrix (fun a : {i // i ≠ j} => a.val) (fun a : {i // i ≠ j} => a.val)).charpoly := by
  rw [algDerivativeTraceAdjugate]
  simp only [Matrix.trace, Matrix.diag_apply, algAdjugatePrincipal,
    algCharmatrixPrincipal, Matrix.charpoly]

end GraphReconstructionDeckAndAlgebraicSystems
