import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Symplectic
variable {R : Type*} [CommRing R]

def plane : LinearMap.BilinForm R (R × R) :=
  LinearMap.mk₂ R (fun x y => x.1 * y.2 - x.2 * y.1)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

theorem planeAlt : (plane (R := R)).IsAlt := by
  intro x
  simp [plane, mul_comm]

theorem planePerfect : (plane (R := R)).Nondegenerate := by
  constructor <;> intro x hx <;> apply Prod.ext
  · simpa [plane] using hx (0, 1)
  · simpa [plane] using hx (1, 0)
  · simpa [plane] using hx (0, 1)
  · simpa [plane] using hx (1, 0)

def actPlane (a b c d : R) : R × R →ₗ[R] R × R where
  toFun x := (a * x.1 + b * x.2, c * x.1 + d * x.2)
  map_add' := by intros; ext <;> simp <;> ring
  map_smul' := by intros; ext <;> simp <;> ring

theorem planeMultiplier (a b c d : R) (x y : R × R) :
    plane (actPlane a b c d x) (actPlane a b c d y) = (a*d-b*c) * plane x y := by
  simp [plane, actPlane]
  ring

theorem planeAntiIff (a b c d : R) :
    (∀ x y, plane (actPlane a b c d x) (actPlane a b c d y) = -plane x y) ↔
    a*d-b*c = -1 := by
  simp only [planeMultiplier]
  constructor
  · intro h
    simpa [plane] using h (1, 0) (0, 1)
  · intro hd x y
    rw [hd, neg_one_mul]

end SerreUniformitySiegelAndNonSplitCartan.Symplectic
