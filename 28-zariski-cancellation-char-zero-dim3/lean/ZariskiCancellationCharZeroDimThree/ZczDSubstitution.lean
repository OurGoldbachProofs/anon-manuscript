import ZariskiCancellationCharZeroDimThree.ZczDPoints

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]

variable {S : Type} [CommRing S] [Algebra k S] (f : R →ₐ[k] S)

theorem map_firstY (x y z t : R) :
    f (firstY x y z t) = firstY (f x) (f y) (f z) (f t) := by simp [firstY, map_ofNat]

theorem map_firstZ (x z t : R) :
    f (firstZ x z t) = firstZ (f x) (f z) (f t) := by simp [firstZ]

theorem map_firstT (c x y z t : R) :
    f (firstT c x y z t) = firstT (f c) (f x) (f y) (f z) (f t) := by simp [firstT, map_ofNat]

theorem map_secondY (c x y z t : R) :
    f (secondY c x y z t) = secondY (f c) (f x) (f y) (f z) (f t) := by
  simp [secondY, secondT, map_ofNat]

theorem map_secondZ (c x y z t : R) :
    f (secondZ c x y z t) = secondZ (f c) (f x) (f y) (f z) (f t) := by
  simp [secondZ, secondT]

theorem map_secondT (c x y z t : R) :
    f (secondT c x y z t) = secondT (f c) (f x) (f y) (f z) (f t) := by
  simp [secondT]

def toSecondRing (c : k) : Polynomial (A₁ k) →ₐ[k] Polynomial (A₂ k) :=
  let q := Charts.base (relation k 2)
  firstPoint (algebraMap k _ c) (q 0) (q 1) (q 2) Polynomial.X (base_eq k 2)

def toFirstRing (c : k) (hc : 2*c = 1) : Polynomial (A₂ k) →ₐ[k] Polynomial (A₁ k) :=
  let q := Charts.base (relation k 1)
  secondPoint (algebraMap k _ c) (q 0) (q 1) (q 2) Polynomial.X
    (half_map c hc _) (first_base_eq k)

end ZariskiCancellationCharZeroDimThree.Danielewski
