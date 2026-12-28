import NoetherCalogeroMoserAndBrauerObstructions.NcmCSkewPivot

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Skew

open Matrix

variable {F : Type*} [Field F] {n : ℕ}

/-- Schur elimination preserves the rank-one symmetric part. -/
theorem reducedPair (B : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (v : Fin (n+1) → F) (h : ∀ i j, B i j + B j i = 2 * v i * v j)
    (i : Fin (n+1)) (hi : v i ≠ 0) (hd : B i i = v i * v i)
    (j l : Fin n) :
    let w := fun t : Fin n => v (i.succAbove t) - B (i.succAbove t) i / v i
    pivotComplement B i j l + pivotComplement B i l j = 2 * w j * w l := by
  dsimp only [pivotComplement, of_apply]
  rw [hd, eq_sub_of_add_eq (h i (i.succAbove l)), eq_sub_of_add_eq (h i (i.succAbove j)),
      eq_sub_of_add_eq (h (i.succAbove j) (i.succAbove l))]
  field_simp
  ring

theorem reduceSquare (h₂ : (2 : F) ≠ 0)
    (ih : ∀ (B : Matrix (Fin n) (Fin n) F) (v : Fin n → F),
      (∀ i j, B i j + B j i = 2 * v i * v j) → IsSquare B.det)
    (B : Matrix (Fin (n+1)) (Fin (n+1)) F) (v : Fin (n+1) → F)
    (h : ∀ i j, B i j + B j i = 2 * v i * v j)
    (i : Fin (n+1)) (hi : v i ≠ 0) : IsSquare B.det := by
  have hd : B i i = v i * v i := by
    apply mul_left_cancel₀ h₂
    rw [← mul_assoc]
    exact (two_mul (B i i)).trans (h i i)
  have hne : B i i ≠ 0 := hd.symm ▸ mul_ne_zero hi hi
  rw [detPivot B i hne, hd]
  exact IsSquare.mul ⟨v i, rfl⟩ (ih _
    (fun t => v (i.succAbove t) - B (i.succAbove t) i / v i) (reducedPair B v h i hi hd))

end NoetherCalogeroMoserAndBrauerObstructions.Skew
