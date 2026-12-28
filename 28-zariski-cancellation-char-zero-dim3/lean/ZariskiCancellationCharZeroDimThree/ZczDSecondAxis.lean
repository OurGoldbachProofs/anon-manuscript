import ZariskiCancellationCharZeroDimThree.ZczDSecondShear
import ZariskiCancellationCharZeroDimThree.ZczDAxis

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k : Type} [Field k]

def axis₂ (k : Type) [Field k] : A₂ k →ₐ[k] Polynomial k :=
  point₂ (k := k) (R := Polynomial k) Polynomial.X 0 1 (by simp)

theorem axis₂_x (k : Type) [Field k] : axis₂ k (x₂ k) = Polynomial.X := by
  rw [axis₂, point₂_x (R := Polynomial k)]

theorem axis₂_y (k : Type) [Field k] : axis₂ k (y₂ k) = 0 := by
  rw [axis₂, point₂_y (R := Polynomial k)]

theorem axis₂_z (k : Type) [Field k] : axis₂ k (z₂ k) = 1 := by
  rw [axis₂, point₂_z (R := Polynomial k)]

theorem x₂_nonzero (k : Type) [Field k] : x₂ k ≠ 0 :=
  fun h => x₂_not_scalar 0 ((map_zero (algebraMap k _)).trans h.symm)

theorem axis₂_left_inverse (p : Polynomial k) :
    axis₂ k (Polynomial.aeval (x₂ k) p) = p := by
  have h : (axis₂ k).comp (Polynomial.aeval (x₂ k)) = AlgHom.id k (Polynomial k) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, Polynomial.aeval_X, axis₂_x, AlgHom.id_apply]
  exact DFunLike.congr_fun h p

theorem second_to_axis {R : Type} [CommRing R] [Algebra k R] (f : A₂ k →ₐ[k] R)
    (hu : IsUnit (f (x₂ k))) :
    ∃ t : R, expPoint (shear₂ k) f t = f.comp ((Polynomial.aeval (x₂ k)).comp (axis₂ k)) := by
  obtain ⟨b, hb⟩ := (hu.pow 2).exists_right_inv
  let t := b * (1 - f (z₂ k))
  have hz : expPoint (shear₂ k) f t (z₂ k) = 1 := by
    rw [shear₂_z]
    unfold t
    rw [← mul_assoc, hb, one_mul, add_sub_cancel]
  refine ⟨t, second_ext_point ?_ ?_ ?_⟩
  · rw [shear₂_x, AlgHom.comp_apply, AlgHom.comp_apply, axis₂_x, Polynomial.aeval_X]
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, axis₂_y, map_zero, map_zero]
    apply (hu.pow 2).mul_left_cancel
    have he := congrArg (expPoint (shear₂ k) f t) (second_eq k)
    rw [map_mul, map_pow, map_sub, map_pow, map_one, shear₂_x, hz, one_pow, sub_self] at he
    rw [he, mul_zero]
  · rw [hz, AlgHom.comp_apply, AlgHom.comp_apply, axis₂_z, map_one, map_one]

theorem axis₂_retraction {a : A₂ k} (ha : a ∈ expFixed (shear₂ k)) :
    Polynomial.aeval (x₂ k) (axis₂ k a) = a := by
  let : IsDomain (A₂ k) := surface_domain k 2
  let K := FractionRing (A₂ k)
  let f := IsScalarTower.toAlgHom k (A₂ k) K
  have hi : Function.Injective f := IsFractionRing.injective (A₂ k) K
  have hu : IsUnit (f (x₂ k)) := isUnit_iff_ne_zero.mpr
    fun h => x₂_nonzero k (hi (h.trans (map_zero f).symm))
  obtain ⟨t, ht⟩ := second_to_axis f hu
  apply hi
  have hv := expFixed_eval ha f t
  rw [ht] at hv
  exact hv

end ZariskiCancellationCharZeroDimThree.Danielewski
