import GraphReconstructionDeckAndAlgebraicSystems.GrdConjugacy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

def dropIndex (A : Matrix V V ℤ) (v : V) : Matrix {x // x ≠ v} {x // x ≠ v} ℤ :=
  A.submatrix Subtype.val Subtype.val

theorem dropProduct (A B : Matrix V V ℤ) (v : V)
    (h : ∀ i j : V, i ≠ v → j ≠ v → A i v * B v j = 0) :
    dropIndex (A * B) v = dropIndex A v * dropIndex B v := by
  ext i j
  simp only [dropIndex, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (· ≠ v)]
  have e : (∑ k : {x // ¬x ≠ v}, A i k * B k j) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [not_not.mp k.property]
    exact h i j i.property j.property
  rw [e, add_zero]

theorem dropTransport {A B Q : Matrix V V ℤ} (h : Transports Q A B) (v : V)
    (e : ∀ i, i ≠ v → Q i v = 0 ∧ Q v i = 0) :
    Transports (dropIndex Q v) (dropIndex A v) (dropIndex B v) := by
  constructor
  · rw [← dropProduct Q Q v (fun i _ hi _ => by rw [(e i hi).1, zero_mul]), h.1]
    change (9 : ℤ) • ((1 : Matrix V V ℤ).submatrix _ _) = _
    rw [Matrix.submatrix_one _ Subtype.val_injective]
  · rw [← dropProduct A Q v (fun _ j _ hj => by rw [(e j hj).2, mul_zero]),
      ← dropProduct Q B v (fun i _ hi _ => by rw [(e i hi).1, zero_mul]), h.2]

end GraphReconstructionDeckAndAlgebraicSystems
