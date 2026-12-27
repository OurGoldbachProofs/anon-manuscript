import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Symplectic
variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

def productForm (B : LinearMap.BilinForm R V) (C : LinearMap.BilinForm R W) (a b : R) :
    LinearMap.BilinForm R (V × W) :=
  LinearMap.mk₂ R (fun x y => a * B x.1 y.1 + b * C x.2 y.2)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

theorem productAlt {B : LinearMap.BilinForm R V} {C : LinearMap.BilinForm R W}
    (hB : B.IsAlt) (hC : C.IsAlt) (a b : R) : (productForm B C a b).IsAlt := by
  intro x
  simp only [productForm, LinearMap.mk₂_apply, hB x.1, hC x.2, mul_zero, add_zero]

theorem productPerfect {B : LinearMap.BilinForm R V} {C : LinearMap.BilinForm R W}
    (hB : B.Nondegenerate) (hC : C.Nondegenerate) {a b : R} (ha : IsUnit a) (hb : IsUnit b) :
    (productForm B C a b).Nondegenerate := by
  constructor
  · intro x hx
    refine Prod.ext (hB.1 _ ?_) (hC.1 _ ?_)
    · intro v
      apply ha.mul_left_cancel
      simpa [productForm] using hx (v, 0)
    · intro w
      apply hb.mul_left_cancel
      simpa [productForm] using hx (0, w)
  · intro x hx
    refine Prod.ext (hB.2 _ ?_) (hC.2 _ ?_)
    · intro v
      apply ha.mul_left_cancel
      simpa [productForm] using hx (v, 0)
    · intro w
      apply hb.mul_left_cancel
      simpa [productForm] using hx (0, w)

end SerreUniformitySiegelAndNonSplitCartan.Symplectic
