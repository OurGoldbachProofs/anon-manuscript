import ZariskiCancellationCharZeroDimThree.ZczDQuadric

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]

theorem quadric_poly (k : Type) [CommRing k] :
    Polynomial.C (x k) * Polynomial.C (y k) = Polynomial.C (z k) ^ 2 - 1 := by
  rw [← map_mul, quadric, map_sub, map_one, map_pow]

def shearX (k : Type) [CommRing k] : A₁ k →ₐ[k] Polynomial (A₁ k) :=
  point (k := k) (R := Polynomial (A₁ k)) _ _ _ (shear_relation (R := Polynomial (A₁ k)) (quadric_poly k) Polynomial.X)

def shearY (k : Type) [CommRing k] : A₁ k →ₐ[k] Polynomial (A₁ k) :=
  point (k := k) (R := Polynomial (A₁ k)) _ _ _ (shear_reverse_relation (R := Polynomial (A₁ k)) (quadric_poly k) Polynomial.X)

theorem shearX_x (f : A₁ k →ₐ[k] R) (t : R) : expPoint (shearX k) f t (x k) = f (x k) := by
  rw [expPoint, AlgHom.comp_apply, shearX, point_x (R := Polynomial (A₁ k)), Polynomial.aevalTower_C]

theorem shearX_y (f : A₁ k →ₐ[k] R) (t : R) :
    expPoint (shearX k) f t (y k) = f (y k) + 2*f (z k)*t + f (x k)*t^2 := by
  rw [expPoint, AlgHom.comp_apply, shearX, point_y (R := Polynomial (A₁ k))]
  simp only [map_add, map_mul, map_pow, map_ofNat, Polynomial.aevalTower_C, Polynomial.aevalTower_X]

theorem shearX_z (f : A₁ k →ₐ[k] R) (t : R) :
    expPoint (shearX k) f t (z k) = f (z k) + f (x k)*t := by
  rw [expPoint, AlgHom.comp_apply, shearX, point_z (R := Polynomial (A₁ k))]
  simp only [map_add, map_mul, Polynomial.aevalTower_C, Polynomial.aevalTower_X]

theorem shearY_x (f : A₁ k →ₐ[k] R) (t : R) :
    expPoint (shearY k) f t (x k) = f (x k) + 2*f (z k)*t + f (y k)*t^2 := by
  rw [expPoint, AlgHom.comp_apply, shearY, point_x (R := Polynomial (A₁ k))]
  simp only [map_add, map_mul, map_pow, map_ofNat, Polynomial.aevalTower_C, Polynomial.aevalTower_X]

theorem shearY_y (f : A₁ k →ₐ[k] R) (t : R) : expPoint (shearY k) f t (y k) = f (y k) := by
  rw [expPoint, AlgHom.comp_apply, shearY, point_y (R := Polynomial (A₁ k)), Polynomial.aevalTower_C]

theorem shearY_z (f : A₁ k →ₐ[k] R) (t : R) :
    expPoint (shearY k) f t (z k) = f (z k) + f (y k)*t := by
  rw [expPoint, AlgHom.comp_apply, shearY, point_z (R := Polynomial (A₁ k))]
  simp only [map_add, map_mul, Polynomial.aevalTower_C, Polynomial.aevalTower_X]

theorem shearX_action (k : Type) [CommRing k] : IsExpMap (shearX k) := by
  intro S _ _ f
  constructor
  · apply quadric_ext <;> simp [shearX_x, shearX_y, shearX_z]
  · intro s t
    apply quadric_ext <;> simp only [shearX_x, shearX_y, shearX_z] <;> ring

theorem shearY_action (k : Type) [CommRing k] : IsExpMap (shearY k) := by
  intro S _ _ f
  constructor
  · apply quadric_ext <;> simp [shearY_x, shearY_y, shearY_z]
  · intro s t
    apply quadric_ext <;> simp only [shearY_x, shearY_y, shearY_z] <;> ring

end ZariskiCancellationCharZeroDimThree.Danielewski
