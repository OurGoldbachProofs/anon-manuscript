import ZariskiCancellationCharZeroDimThree.ZczACubicPath
import ZariskiCancellationCharZeroDimThree.ZczAPlaneCoordinate
import ZariskiCancellationCharZeroDimThree.ZczACubicSection
import Mathlib.RingTheory.Localization.FractionRing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type} [Field k] [CharZero k]

/-- Inside any polynomial plane subalgebra containing x, the element x itself
is a coordinate of that plane. This uses the section and the affine generic fiber. -/
theorem aeh_cubic_plane [IsDomain (Cubic.A k)]
    (i : MvPolynomial (Fin 2) k →ₐ[k] Cubic.A k) (hi : Function.Injective i)
    (f : MvPolynomial (Fin 2) k) (hf : i f = Cubic.x k) :
    ∃ g : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k, g f = MvPolynomial.X 0 := by
  let L := FractionRing (Cubic.A k)
  let q : Cubic.A k →ₐ[k] L := IsScalarTower.toAlgHom k (Cubic.A k) L
  have hq : Function.Injective q := IsFractionRing.injective (Cubic.A k) L
  have hx : q (Cubic.x k) ≠ 0 := by
    intro h
    have hx := hq (h.trans (map_zero q).symm)
    have hx' := aeh_cubicSection_x (k := k)
    rw [hx, map_zero] at hx'
    exact Polynomial.X_ne_zero hx'.symm
  let s := aeh_cubicSection k
  let p := (Polynomial.aeval (R := k) (q (Cubic.x k))).comp s
  have hp : p (Cubic.x k) = q (Cubic.x k) := by
    rw [AlgHom.comp_apply, show s (Cubic.x k) = Polynomial.X from aeh_cubicSection_x,
      Polynomial.aeval_X]
  obtain ⟨j, jx, j0, j1⟩ := aeh_cubic_path p q hx hp
  have hj : Function.Injective j := by
    intro a b h
    apply hq
    rw [← j1, AlgHom.comp_apply, AlgHom.comp_apply, h]
  have hv : (s.comp i) f = Polynomial.X := by
    rw [AlgHom.comp_apply, hf]
    exact aeh_cubicSection_x
  apply aeh_plane_coordinate (s.comp i) hv (j.comp i) (hj.comp hi)
  · exact ⟨q (Cubic.x k), by rw [AlgHom.comp_apply, hf, jx]⟩
  · intro a ha
    change s (i a) = 0 at ha
    have he := DFunLike.congr_fun j0 (i a)
    rw [show p (i a) = Polynomial.aeval (R := k) (q (Cubic.x k)) (s (i a)) by rfl,
      ha, map_zero] at he
    exact he

end ZariskiCancellationCharZeroDimThree
