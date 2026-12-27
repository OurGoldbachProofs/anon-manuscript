import SerreUniformitySiegelAndNonSplitCartan.SusGBinomial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Adelic

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

variable {R : Type*} [Ring R] {p : ℕ}

theorem squareGain {x y : R} {n : ℕ} (h : (p : R)^(n+1) ∣ x - (p : R)^n * y)
    (hy : y^2 = 0) : (p : R)^(n+1) ∣ x^2 := by
  let z := (p : R)^n * y
  have hz : z^2 = 0 := by
    unfold z
    rw [((Nat.cast_commute p y).pow_left n).mul_pow, hy, mul_zero]
  have h₁ : (p : R)^(n+1) ∣ (x - z) * x := h.mul_right _
  have h₂ : (p : R)^(n+1) ∣ z * (x - z) := by
    obtain ⟨u, hu⟩ := h
    change x - z = _ at hu
    rw [hu, ← mul_assoc, ← ((Nat.cast_commute p z).pow_left (n+1)).eq, mul_assoc]
    exact dvd_mul_right _ _
  convert dvd_add h₁ h₂ using 1
  rw [sub_mul, mul_sub, ← sq z, hz, sub_zero, sub_add_cancel, sq]

/-- A lift of a transvection produces its prescribed tangent direction at every depth. -/
theorem liftPowers (hp : p.Prime) (h5 : 5 ≤ p) {a y : R}
    (hy : y^2 = 0) (h : (p : R) ∣ a - 1 - y) (n : ℕ) :
    (p : R)^(n+1) ∣ a^(p^n) - 1 - (p : R)^n * y := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have ht := singleStep hp h5 (squareGain ih hy)
    rw [sub_add_cancel, ← pow_mul, ← pow_succ] at ht
    have hd : (p : R)^(n+2) ∣ (p : R) * (a^(p^n) - 1 - (p : R)^n * y) := by
      rw [pow_succ' _ (n+1)]
      exact mul_dvd_mul_left _ ih
    rw [mul_sub, ← mul_assoc, ← pow_succ'] at hd
    simpa only [sub_add_sub_cancel] using dvd_add ht hd

end SerreUniformitySiegelAndNonSplitCartan.Adelic
