import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Symplectic
variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- The necessary relation is a + b · multiplier = 0. -/
def balanced (B : LinearMap.BilinForm R V) (C : LinearMap.BilinForm R W)
    (a b : R) (f : V →ₗ[R] W) : Prop :=
  ∀ x y, a * B x y + b * C (f x) (f y) = 0

theorem balanceOfMultiplier {B : LinearMap.BilinForm R V} {C : LinearMap.BilinForm R W}
    {f : V →ₗ[R] W} {a b c : R} (h : ∀ x y, C (f x) (f y) = c * B x y)
    (hc : a + b * c = 0) : balanced B C a b f := by
  intro x y
  rw [h, ← mul_assoc, ← add_mul, hc, zero_mul]

theorem balanceNecessary {B : LinearMap.BilinForm R V} {C : LinearMap.BilinForm R W}
    {f : V →ₗ[R] W} {a b c : R} (h : ∀ x y, C (f x) (f y) = c * B x y)
    (x y : V) (hxy : B x y = 1) (hf : balanced B C a b f) : a + b * c = 0 := by
  simpa only [h, hxy, mul_one] using hf x y

theorem balanceAnti {B : LinearMap.BilinForm R V} {C : LinearMap.BilinForm R W}
    {f : V →ₗ[R] W} {a : R} (h : ∀ x y, C (f x) (f y) = -a * B x y) :
    balanced B C a 1 f :=
  balanceOfMultiplier h (by simp)

end SerreUniformitySiegelAndNonSplitCartan.Symplectic
