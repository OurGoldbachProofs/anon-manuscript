import ZariskiCancellationCharZeroDimThree.ZczDPoints
import ZariskiCancellationCharZeroDimThree.ZczEInvariants

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]

def x (k : Type) [CommRing k] : A₁ k := Charts.coord (relation k 1) 0
def y (k : Type) [CommRing k] : A₁ k := Charts.coord (relation k 1) 1
def z (k : Type) [CommRing k] : A₁ k := Charts.coord (relation k 1) 2

theorem quadric (k : Type) [CommRing k] : x k * y k = z k ^ 2 - 1 := by
  have h := coord_eq k 1
  simpa only [x, y, z, pow_one] using h

theorem quadric_map (f : A₁ k →ₐ[k] R) : f (x k) * f (y k) = f (z k) ^ 2 - 1 := by
  simpa only [map_mul, map_pow, map_sub, map_one] using congrArg f (quadric k)

def point (a b d : R) (h : a * b = d ^ 2 - 1) : A₁ k →ₐ[k] R :=
  Charts.atPoint (h := relation k 1) (xyz a b d)
    ((relation_iff _ 1).mpr (by rw [pow_one]; exact h))

theorem point_x (a b d : R) (h : a * b = d ^ 2 - 1) : point a b d h (x k) = a := by
  rw [point, x, Charts.atPoint_coord, xyz_zero]

theorem point_y (a b d : R) (h : a * b = d ^ 2 - 1) : point a b d h (y k) = b := by
  rw [point, y, Charts.atPoint_coord, xyz_one]

theorem point_z (a b d : R) (h : a * b = d ^ 2 - 1) : point a b d h (z k) = d := by
  rw [point, z, Charts.atPoint_coord, xyz_two]

theorem quadric_ext {f g : A₁ k →ₐ[k] R} (hx : f (x k) = g (x k))
    (hy : f (y k) = g (y k)) (hz : f (z k) = g (z k)) : f = g :=
  extSurface (k := k) (R := R) (n := 1) (f := f) (g := g) hx hy hz

theorem shear_relation {a b d : R} (h : a * b = d ^ 2 - 1) (s : R) :
    a * (b + 2*d*s + a*s^2) = (d + a*s)^2 - 1 := by
  linear_combination h

theorem shear_reverse_relation {a b d : R} (h : a * b = d ^ 2 - 1) (s : R) :
    (a + 2*d*s + b*s^2) * b = (d + b*s)^2 - 1 := by
  linear_combination h

end ZariskiCancellationCharZeroDimThree.Danielewski
