import ZariskiCancellationCharZeroDimThree.ZczDSurfaces
import ZariskiCancellationCharZeroDimThree.ZczDFormulas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]

def firstPoint (c x y z t : R) (h : x ^ 2 * y = z ^ 2 - 1) :
    Polynomial (A₁ k) →ₐ[k] R :=
  Charts.cylPoint (h := relation k 1) (xyz x (firstY x y z t) (firstZ x z t))
    ((relation_iff _ 1).mpr (by rw [pow_one]; exact first_relation h t)) (firstT c x y z t)

def secondPoint (c x y z t : R) (hc : 2*c = 1) (h : x * y = z ^ 2 - 1) :
    Polynomial (A₂ k) →ₐ[k] R :=
  Charts.cylPoint (h := relation k 2) (xyz x (secondY c x y z t) (secondZ c x y z t))
    ((relation_iff _ 2).mpr (second_relation hc h t)) (secondT c x y z t)

theorem firstPoint_base (c x y z t : R) (h : x ^ 2 * y = z ^ 2 - 1) (i : Fin 3) :
    firstPoint c x y z t h (Charts.base (relation k 1) i) =
      xyz x (firstY x y z t) (firstZ x z t) i := by
  rw [firstPoint, Charts.cylPoint_base]

theorem secondPoint_base (c x y z t : R) (hc : 2*c = 1) (h : x * y = z ^ 2 - 1) (i : Fin 3) :
    secondPoint c x y z t hc h (Charts.base (relation k 2) i) =
      xyz x (secondY c x y z t) (secondZ c x y z t) i := by
  rw [secondPoint, Charts.cylPoint_base]

theorem firstPoint_X (c x y z t : R) (h : x ^ 2 * y = z ^ 2 - 1) :
    firstPoint (k := k) c x y z t h Polynomial.X = firstT c x y z t := by
  rw [firstPoint, Charts.cylPoint_X]

theorem secondPoint_X (c x y z t : R) (hc : 2*c = 1) (h : x * y = z ^ 2 - 1) :
    secondPoint (k := k) c x y z t hc h Polynomial.X = secondT c x y z t := by
  rw [secondPoint, Charts.cylPoint_X]

theorem half_map (c : k) (hc : 2*c = 1) (R : Type) [CommRing R] [Algebra k R] :
    2 * algebraMap k R c = 1 := by
  simpa only [map_mul, map_ofNat, map_one] using congrArg (algebraMap k R) hc

theorem first_base_eq (k : Type) [CommRing k] :
    let v := Charts.base (relation k 1)
    v 0 * v 1 = v 2 ^ 2 - 1 := by
  simpa only [pow_one] using base_eq k 1

end ZariskiCancellationCharZeroDimThree.Danielewski
