import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Universal.Frequency

variable {K : Type*} [CommRing K] {n v : ℕ}

def phase (G : Matrix (Fin n) (Fin n) K) (t : Fin n → K) :=
  Matrix.diagonal t * G + (Matrix.diagonal t * G).transpose + Matrix.diagonal t

theorem phaseSymmetric (G : Matrix (Fin n) (Fin n) K) (t : Fin n → K) :
    (phase G t).transpose = phase G t := by
  simp [phase, add_comm]

variable [CharP K 2]

theorem phaseDiagonal (G : Matrix (Fin n) (Fin n) K) (t x : Fin n → K) :
    dotProduct x ((phase G t).mulVec x) = ∑ i, t i * x i ^ 2 := by
  rw [phase, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
    Matrix.dotProduct_transpose_mulVec, CharTwo.add_self_eq_zero, zero_add]
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- Tangent matrix of Zᵀ M Z with M linear in t. -/
def tangent (G : Matrix (Fin n) (Fin n) K) (t dt : Fin n → K)
    (Z dZ : Matrix (Fin n) (Fin v) K) :=
  dZ.transpose * phase G t * Z + Z.transpose * phase G t * dZ +
    Z.transpose * phase G dt * Z

theorem diagonalCancellation (G : Matrix (Fin n) (Fin n) K) (t dt : Fin n → K)
    (Z dZ : Matrix (Fin n) (Fin v) K) (a : Fin v → K) :
    dotProduct a ((tangent G t dt Z dZ).mulVec a) =
      ∑ i, dt i * (Z.mulVec a i) ^ 2 := by
  have ht : (dZ.transpose * phase G t * Z).transpose = Z.transpose * phase G t * dZ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      phaseSymmetric, Matrix.mul_assoc]
  rw [tangent, ← ht, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
    Matrix.dotProduct_transpose_mulVec, CharTwo.add_self_eq_zero, zero_add,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    dotProduct_comm, phaseDiagonal]

theorem inclusionExponent (n d a r : ℤ) :
    2 * (n - 1 - d - a) - (r - 2 * a) = 2 * (n - 1 - d) - r := by ring

#print axioms phaseDiagonal
#print axioms diagonalCancellation
#print axioms inclusionExponent
#print axioms phaseSymmetric

end Char2Symplectic.Universal.Frequency
