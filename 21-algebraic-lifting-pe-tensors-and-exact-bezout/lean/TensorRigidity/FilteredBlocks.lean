import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TensorRigidity.FilteredBlocks

open Matrix

variable {m n R S : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [CommRing R] [CommRing S]

/-- Specialization after multiplying each internal column by a parameter.
The external columns may have nonzero entries in the internal rows. -/
theorem initial_minor (φ : R →+* S) (u : R) (hu : φ u = 0)
    (A B : Matrix m m R) (L : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R) :
    φ (fromBlocks (A + u • B) L (u • C) D).det = φ A.det * φ D.det := by
  rw [RingHom.map_det, RingHom.map_det, RingHom.map_det]
  change ((fromBlocks (A + u • B) L (u • C) D).map φ).det = (A.map φ).det * (D.map φ).det
  rw [fromBlocks_map]
  have hA : (A + u • B).map φ = A.map φ := by
    ext i j
    simp [hu, smul_eq_mul]
  have hC : (u • C).map φ = 0 := by
    ext i j
    simp [hu, smul_eq_mul]
  rw [hA, hC, det_fromBlocks_zero₂₁]

/-- A fixed lift can be cleared before taking the initial form. -/
theorem fixed_lift (A : Matrix m m R) (C : Matrix n m R) (D : Matrix n n R)
    (L : Matrix m n R) :
    (fromBlocks A (L * D) C D).det = (A - L * C).det * D.det := by
  let E := fromBlocks (1 : Matrix m m R) (-L) (0 : Matrix n m R) (1 : Matrix n n R)
  have h : E.det = 1 := by simp [E]
  have hmul : E * fromBlocks A (L * D) C D = fromBlocks (A - L * C) 0 C D := by
    simp [E, fromBlocks_multiply, sub_eq_add_neg]
  have he := congrArg Matrix.det hmul
  simpa only [det_mul, h, one_mul, det_fromBlocks_zero₁₂] using he

theorem rank_budget (a b r : ℕ) (p : Prop)
    (h : ∀ i j : ℕ, i + j = r + 1 → i ≤ a → j ≤ b → ¬p) (hp : p) :
    a + b ≤ r := by
  by_contra! hs
  exact h (min a (r+1)) (r+1 - a) (by omega) (by omega) (by omega) hp

end TensorRigidity.FilteredBlocks
