import ZariskiCancellationCharZeroDimThree.ZczDNoncancellation
import Mathlib.RingTheory.Localization.FractionRing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k : Type} [Field k]

def axis (k : Type) [Field k] : A₁ k →ₐ[k] Polynomial k :=
  point (k := k) (R := Polynomial k) Polynomial.X 0 1 (by simp)

theorem axis_x (k : Type) [Field k] : axis k (x k) = Polynomial.X := by
  rw [axis, point_x (R := Polynomial k)]

theorem axis_y (k : Type) [Field k] : axis k (y k) = 0 := by
  rw [axis, point_y (R := Polynomial k)]

theorem axis_z (k : Type) [Field k] : axis k (z k) = 1 := by
  rw [axis, point_z (R := Polynomial k)]

theorem x_nonzero (k : Type) [Field k] : x k ≠ 0 := by
  intro h
  have e := axis_x k
  rw [h, map_zero] at e
  exact Polynomial.X_ne_zero e.symm

theorem x_nonunit (k : Type) [Field k] : ¬IsUnit (x k) := by
  intro h
  have e := h.map (axis k)
  rw [axis_x] at e
  exact Polynomial.irreducible_X.not_isUnit e

theorem axis_retraction {a : A₁ k} (ha : a ∈ expFixed (shearX k)) :
    Polynomial.aeval (x k) (axis k a) = a := by
  let : IsDomain (A₁ k) := surface_domain k 1
  let K := FractionRing (A₁ k)
  let f := IsScalarTower.toAlgHom k (A₁ k) K
  have hi : Function.Injective f := IsFractionRing.injective (A₁ k) K
  have hu : IsUnit (f (x k)) := isUnit_iff_ne_zero.mpr
    fun h => x_nonzero k (hi (h.trans (map_zero f).symm))
  obtain ⟨t, hz, hy⟩ := shear_to_axis f hu
  have he : expPoint (shearX k) f t =
      f.comp ((Polynomial.aeval (x k)).comp (axis k)) := by
    apply quadric_ext
    · rw [shearX_x, AlgHom.comp_apply, AlgHom.comp_apply, axis_x, Polynomial.aeval_X]
    · rw [hy, AlgHom.comp_apply, AlgHom.comp_apply, axis_y, map_zero, map_zero]
    · rw [hz, AlgHom.comp_apply, AlgHom.comp_apply, axis_z, map_one, map_one]
  apply hi
  have hv := expFixed_eval ha f t
  rw [he] at hv
  exact hv

theorem axis_characterization (a : A₁ k) :
    a ∈ expFixed (shearX k) ↔ ∃ p : Polynomial k, Polynomial.aeval (x k) p = a := by
  constructor
  · exact fun ha => ⟨axis k a, axis_retraction ha⟩
  · rintro ⟨p, rfl⟩
    have hx : x k ∈ expFixed (shearX k) := by
      rw [mem_expFixed, shearX, point_x (R := Polynomial (A₁ k))]
    induction p using Polynomial.induction_on with
    | C c => rw [Polynomial.aeval_C]; exact (expFixed _).algebraMap_mem c
    | add _ _ hp hq => rw [map_add]; exact (expFixed _).add_mem hp hq
    | monomial n c ih =>
      rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
      exact (expFixed _).mul_mem ih hx

end ZariskiCancellationCharZeroDimThree.Danielewski
