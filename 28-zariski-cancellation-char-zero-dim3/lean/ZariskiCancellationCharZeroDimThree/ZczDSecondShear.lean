import ZariskiCancellationCharZeroDimThree.ZczDNoncancellation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

def point₂ (a b d : R) (h : a^2*b = d^2-1) : A₂ k →ₐ[k] R :=
  Charts.atPoint (h := relation k 2) (xyz a b d) ((relation_iff _ 2).mpr h)

theorem point₂_x (a b d : R) (h : a^2*b = d^2-1) : point₂ a b d h (x₂ k) = a := by
  rw [point₂, x₂, Charts.atPoint_coord, xyz_zero]

theorem point₂_y (a b d : R) (h : a^2*b = d^2-1) : point₂ a b d h (y₂ k) = b := by
  rw [point₂, y₂, Charts.atPoint_coord, xyz_one]

theorem point₂_z (a b d : R) (h : a^2*b = d^2-1) : point₂ a b d h (z₂ k) = d := by
  rw [point₂, z₂, Charts.atPoint_coord, xyz_two]

theorem second_poly (k : Type) [Field k] :
    Polynomial.C (x₂ k) ^ 2 * Polynomial.C (y₂ k) = Polynomial.C (z₂ k) ^ 2 - 1 := by
  rw [← map_pow, ← map_mul, second_eq, map_sub, map_one, map_pow]

def shear₂ (k : Type) [Field k] : A₂ k →ₐ[k] Polynomial (A₂ k) :=
  point₂ (k := k) (R := Polynomial (A₂ k)) (Polynomial.C (x₂ k)) _ _
    (shear_relation (R := Polynomial (A₂ k)) (second_poly k) Polynomial.X)

theorem shear₂_x (f : A₂ k →ₐ[k] R) (t : R) : expPoint (shear₂ k) f t (x₂ k) = f (x₂ k) := by
  rw [expPoint, AlgHom.comp_apply, shear₂, point₂_x (R := Polynomial (A₂ k)),
    Polynomial.aevalTower_C]

theorem shear₂_y (f : A₂ k →ₐ[k] R) (t : R) :
    expPoint (shear₂ k) f t (y₂ k) = f (y₂ k) + 2*f (z₂ k)*t + f (x₂ k)^2*t^2 := by
  rw [expPoint, AlgHom.comp_apply, shear₂, point₂_y (R := Polynomial (A₂ k))]
  simp only [map_add, map_mul, map_pow, map_ofNat, Polynomial.aevalTower_C, Polynomial.aevalTower_X]

theorem shear₂_z (f : A₂ k →ₐ[k] R) (t : R) :
    expPoint (shear₂ k) f t (z₂ k) = f (z₂ k) + f (x₂ k)^2*t := by
  rw [expPoint, AlgHom.comp_apply, shear₂, point₂_z (R := Polynomial (A₂ k))]
  simp only [map_add, map_mul, map_pow, Polynomial.aevalTower_C, Polynomial.aevalTower_X]

theorem second_ext_point {f g : A₂ k →ₐ[k] R} (hx : f (x₂ k) = g (x₂ k))
    (hy : f (y₂ k) = g (y₂ k)) (hz : f (z₂ k) = g (z₂ k)) : f = g :=
  extSurface (k := k) (R := R) (n := 2) (f := f) (g := g) hx hy hz

theorem shear₂_action (k : Type) [Field k] : IsExpMap (shear₂ k) := by
  intro S _ _ f
  constructor
  · apply second_ext_point <;> simp [shear₂_x, shear₂_y, shear₂_z]
  · intro s t
    apply second_ext_point <;> simp only [shear₂_x, shear₂_y, shear₂_z] <;> ring

end ZariskiCancellationCharZeroDimThree.Danielewski
