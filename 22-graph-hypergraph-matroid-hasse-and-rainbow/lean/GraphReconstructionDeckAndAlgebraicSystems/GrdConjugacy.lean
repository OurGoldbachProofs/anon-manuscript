import GraphReconstructionDeckAndAlgebraicSystems.GrdAlgDerivative

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V] {A B Q : Matrix V V ℤ}

def Transports (Q A B : Matrix V V ℤ) : Prop :=
  Q * Q = (9 : ℤ) • (1 : Matrix V V ℤ) ∧ A * Q = Q * B

theorem transportDet (h : Transports Q A B) : Q.det ≠ 0 := by
  have e := congrArg Matrix.det h.1
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at e
  intro t
  rw [t, zero_mul] at e
  exact (pow_ne_zero _ (show (9 : ℤ) ≠ 0 by decide)) e.symm

theorem transportChar (h : Transports Q A B) : A.charpoly = B.charpoly := by
  let c : ℤ →+* Polynomial ℤ := Polynomial.C
  have e : A.charmatrix * c.mapMatrix Q = c.mapMatrix Q * B.charmatrix := by
    unfold Matrix.charmatrix
    rw [sub_mul, mul_sub, Matrix.scalar_comm _ (fun _ => Commute.all _ _)]
    congr 1
    simpa only [map_mul] using congrArg c.mapMatrix h.2
  have d := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm _ B.charmatrix.det, ← RingHom.map_det] at d
  exact mul_right_cancel₀ (Polynomial.C_ne_zero.mpr (transportDet h)) d

theorem transportPower (h : Transports Q A B) (k : ℕ) : A ^ k * Q = Q * B ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, mul_assoc, h.2, ← mul_assoc, ih, mul_assoc]

theorem transportTrace (h : Transports Q A B) (k : ℕ) :
    (A ^ k).trace = (B ^ k).trace := by
  have e := Matrix.trace_mul_comm (A ^ k * Q) Q
  rw [mul_assoc, h.1, Matrix.mul_smul, mul_one, transportPower h k, ← mul_assoc,
    h.1, Matrix.smul_mul, one_mul, Matrix.trace_smul, Matrix.trace_smul] at e
  exact mul_left_cancel₀ (show (9 : ℤ) ≠ 0 by decide) e

end GraphReconstructionDeckAndAlgebraicSystems
