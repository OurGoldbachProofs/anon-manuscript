import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CasselsTateHyperelliptic
open Matrix
variable {F : Type} [Field F] [CharP F 2]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

-- For a selected set of blocks, D consists of the inverse slope blocks.
theorem schur (A : Matrix ι ι F) (P : Matrix κ ι F) (D : Matrix κ κ F) [Invertible D] :
    (fromBlocks A Pᵀ P D).det = D.det * (A + Pᵀ * ⅟D * P).det := by
  have neg (Y : Matrix ι ι F) : -Y = Y := by
    ext i j
    exact CharTwo.neg_eq _
  rw [det_fromBlocks₂₂, sub_eq_add_neg, neg]

-- Reduction at the origin of the inverse variables. The homomorphism can be
-- any specialization killing all entries of the lower-right block.
omit [CharP F 2] in
theorem border_constant {R : Type} [CommRing R] (ev : R →+* F)
    (A : Matrix ι ι R) (P : Matrix κ ι R) (D : Matrix κ κ R)
    (h : ∀ i j, ev (D i j) = 0) :
    ev (fromBlocks A Pᵀ P D).det =
      (fromBlocks (A.map ev) (P.map ev)ᵀ (P.map ev) 0).det := by
  rw [ev.map_det]
  congr 1
  ext i j
  cases i <;> cases j <;> first | rfl | exact h _ _

-- The cleared expression in the field of fractions is represented by
-- an actual polynomial whose evaluation is the required bordered determinant.
omit [CharP F 2] in
theorem cleared {R K : Type} [CommRing R] [Field K] [CharP K 2]
    (inc : R →+* K) (ev : R →+* F) (A : Matrix ι ι R)
    (P : Matrix κ ι R) (D : Matrix κ κ R) (h : ∀ i j, ev (D i j) = 0)
    [Invertible (D.map inc)] :
    ∃ p : R, inc p = (D.map inc).det *
      (A.map inc + (P.map inc)ᵀ * ⅟(D.map inc) * P.map inc).det ∧
      ev p = (fromBlocks (A.map ev) (P.map ev)ᵀ (P.map ev) 0).det := by
  refine ⟨(fromBlocks A Pᵀ P D).det, ?_, border_constant ev A P D h⟩
  rw [inc.map_det, ← schur]
  congr 1
  ext i j
  cases i <;> cases j <;> rfl

#print axioms schur
#print axioms border_constant
#print axioms cleared
end CasselsTateHyperelliptic
