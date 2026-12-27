import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Symplectic
variable {K : Type*} [Field K]

def rotatePoint (a b t : K) : K × K :=
  (((1 - t ^ 2) * a - 2 * t * b) / (1 + t ^ 2),
   ((1 - t ^ 2) * b + 2 * t * a) / (1 + t ^ 2))

theorem rotateNorm {a b t : K} (h : a ^ 2 + b ^ 2 = -1) (ht : 1 + t ^ 2 ≠ 0) :
    (rotatePoint a b t).1 ^ 2 + (rotatePoint a b t).2 ^ 2 = -1 := by
  unfold rotatePoint
  dsimp only
  field_simp
  linear_combination (1 + t ^ 2) ^ 2 * h

theorem rotateRecover {a b t : K} (h : a ^ 2 + b ^ 2 = -1) (ht : 1 + t ^ 2 ≠ 0) :
    b * (rotatePoint a b t).1 - a * (rotatePoint a b t).2 = 2 * t / (1 + t ^ 2) ∧
    1 - a * (rotatePoint a b t).1 - b * (rotatePoint a b t).2 = 2 / (1 + t ^ 2) := by
  unfold rotatePoint
  dsimp only
  constructor
  · field_simp
    linear_combination -2 * t * h
  · field_simp
    linear_combination (t ^ 2 - 1) * h

theorem rotateUnique {a b t u : K} (h : a ^ 2 + b ^ 2 = -1) (h2 : (2 : K) ≠ 0)
    (ht : 1 + t ^ 2 ≠ 0) (hu : 1 + u ^ 2 ≠ 0) (he : rotatePoint a b t = rotatePoint a b u) :
    t = u := by
  obtain ⟨h₁, h₂⟩ := rotateRecover h ht
  rw [he, (rotateRecover h hu).1, ← div_mul_eq_mul_div, ← div_mul_eq_mul_div] at h₁
  rw [he, (rotateRecover h hu).2] at h₂
  rw [h₂] at h₁
  exact (mul_left_cancel₀ (div_ne_zero h2 ht) h₁).symm

end SerreUniformitySiegelAndNonSplitCartan.Symplectic
