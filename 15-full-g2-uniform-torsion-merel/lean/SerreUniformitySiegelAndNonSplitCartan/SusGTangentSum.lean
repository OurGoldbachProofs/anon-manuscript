import SerreUniformitySiegelAndNonSplitCartan.SusGBinomial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Adelic

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

variable {R : Type*} [Ring R] {p n : ℕ}

theorem tangentDepth {a x : R}
    (h : (p : R)^(n+1) ∣ a - 1 - (p : R)^n * x) : (p : R)^n ∣ a - 1 := by
  have h₁ := dvd_trans (pow_dvd_pow (p : R) (Nat.le_succ n)) h
  simpa using dvd_add h₁ (dvd_mul_right ((p : R)^n) x)

theorem tangentSum (hn : 1 ≤ n) {a b x y : R}
    (ha : (p : R)^(n+1) ∣ a - 1 - (p : R)^n * x)
    (hb : (p : R)^(n+1) ∣ b - 1 - (p : R)^n * y) :
    (p : R)^(n+1) ∣ a*b - 1 - (p : R)^n * (x+y) := by
  have cross := dvd_trans (pow_dvd_pow (p : R) (show n+1 ≤ n+n by omega))
    (centralDvdMul (tangentDepth ha) (tangentDepth hb))
  convert dvd_add cross (dvd_add ha hb) using 1
  noncomm_ring

end SerreUniformitySiegelAndNonSplitCartan.Adelic
