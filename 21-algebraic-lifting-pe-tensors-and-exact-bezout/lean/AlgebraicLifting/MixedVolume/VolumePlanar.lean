import AlgebraicLifting.MixedVolume.Basic
import AlgebraicLifting.Core.F64Area

/-! # Mixed area of the interpolated rows over the field of order 64 -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open scoped Pointwise
open MeasureTheory Set

theorem mixedVolume_planar (P : Fin 2 → Set (Fin 2 → ℝ)) :
    mixedVolume P = volume.real (P 0 + P 1) - volume.real (P 0) - volume.real (P 1) := by
  have he : (Finset.univ : Finset (Fin 2)).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  have hz : volume.real (0 : Set (Fin 2 → ℝ)) = 0 := by
    rw [← singleton_zero, Measure.real, measure_singleton, ENNReal.toReal_zero]
  rw [mixedVolume, he, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [hz, Finset.sum_insert]
  ring

/-- Change from two function coordinates to product coordinates. -/
theorem volume_pair (P : Set (Fin 2 → ℝ)) :
    volume.real P = volume.real (LinearEquiv.finTwoArrow ℝ ℝ '' P) := by
  have h := (volume_preserving_finTwoArrow ℝ).measure_preimage_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding (MeasurableEquiv.finTwoArrow '' P)
  rw [preimage_image_eq _ MeasurableEquiv.finTwoArrow.injective] at h
  exact congrArg ENNReal.toReal h

open AlgebraicLifting.Core
open AlgebraicLifting.Core.F64 (K poly newton)

theorem hull_pair (p : MvPolynomial (Fin 2) K) :
    LinearEquiv.finTwoArrow ℝ ℝ '' hull (p.support.image Finsupp.equivFunOnFinite) =
      newton p := by
  let L := (LinearEquiv.finTwoArrow ℝ ℝ).toLinearMap
  change L '' _ = _
  rw [hull, L.image_convexHull, Finset.coe_image, image_image, image_image]
  rfl

/-- The standard polarization agrees with the planar normalization for
every pair of polynomials over this field. -/
theorem mixedVolume_pair (f : Fin 2 → MvPolynomial (Fin 2) K) :
    mixedVolume (fun i => hull ((f i).support.image Finsupp.equivFunOnFinite)) =
      F64.mixedVolume (f 0) (f 1) := by
  rw [mixedVolume_planar, volume_pair, volume_pair (hull _), volume_pair (hull _),
    Set.image_add, hull_pair, hull_pair, F64.mixedVolume]

theorem mixedVolume_field64 :
    mixedVolume (fun i =>
      hull ((![poly 0 1, poly 1 0] i).support.image Finsupp.equivFunOnFinite)) = 3868 :=
  (mixedVolume_pair ![poly 0 1, poly 1 0]).trans F64.mixed_volume

end AlgebraicLifting.MixedVolume
