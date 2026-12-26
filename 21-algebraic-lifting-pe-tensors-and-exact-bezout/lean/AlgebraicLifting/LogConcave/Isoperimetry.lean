import AlgebraicLifting.LogConcave.Variation
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Euclidean parallel bodies in Cartesian coordinates. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex Function
open scoped Pointwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P Q R X Y Z : Set (ι → ℝ)} {i j : ι}

open Real Metric WithLp

/-- Pull the closed Euclidean ball back to the coordinate space used
for the polarization. Its ambient function-space norm is the sup norm. -/
def unitBall (ι : Type) [Fintype ι] : Set (ι → ℝ) :=
  toLp 2 ⁻¹' closedBall (0 : EuclideanSpace ℝ ι) 1

theorem unitBall_body (ι : Type) [Fintype ι] : Body (unitBall ι) := by
  let S := closedBall (0 : EuclideanSpace ℝ ι) 1
  have e : unitBall ι = ofLp '' S := by
    ext x
    exact ⟨fun hx => ⟨toLp 2 x, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
  refine ⟨?_, ?_, ⟨0, ?_⟩⟩
  · rw [e]
    exact (isCompact_closedBall _ _).image (PiLp.continuous_ofLp 2 (fun _ : ι => ℝ))
  · intro x hx y hy a b ha hb hab
    exact convex_closedBall (0 : EuclideanSpace ℝ ι) 1 (x := toLp 2 x) (y := toLp 2 y)
      hx hy ha hb hab
  · exact mem_closedBall_self (show (0 : ℝ) ≤ 1 by norm_num)

theorem ball_measure (ι : Type) [Fintype ι] :
    volume (unitBall ι) = volume (closedBall (0 : EuclideanSpace ℝ ι) 1) :=
  (PiLp.volume_preserving_toLp ι).measure_preimage isClosed_closedBall.measurableSet.nullMeasurableSet

theorem disk_area : volume.real (unitBall (Fin 2)) = π := by
  rw [Measure.real, ball_measure, EuclideanSpace.volume_closedBall_fin_two]
  simp [Real.pi_pos.le]

theorem sphere_volume : volume.real (unitBall (Fin 3)) = π * 4 / 3 := by
  rw [Measure.real, ball_measure, EuclideanSpace.volume_closedBall_fin_three]
  simp [ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)]

def surface (P : Set (ι → ℝ)) := variation P (unitBall ι)

theorem surface_limit [Nonempty ι] (p : Body P) :
    Tendsto (fun t : ℝ => (volume.real (P + t • unitBall ι) - volume.real P) / t)
      (𝓝[>] 0) (𝓝 (surface P)) :=
  first_variation p (unitBall_body ι)

theorem euclidean_isoperimetric [Nonempty ι] (p : Body P) :
    let m := Fintype.card ι
    (m : ℝ)^m * volume.real P ^ (m-1) * volume.real (unitBall ι) ≤ surface P ^ m :=
  isoperimetric p (unitBall_body ι)

theorem isoperimetric_plane {A : Set (Fin 2 → ℝ)} (a : Body A) :
    4 * π * volume.real A ≤ surface A ^ 2 := by
  have h := euclidean_isoperimetric a
  rw [disk_area] at h
  norm_num at h
  linarith only [h]

theorem isoperimetric_space {A : Set (Fin 3 → ℝ)} (a : Body A) :
    36 * π * volume.real A ^ 2 ≤ surface A ^ 3 := by
  have h := euclidean_isoperimetric a
  rw [sphere_volume] at h
  norm_num at h
  linarith only [h]

end AlgebraicLifting.LogConcave
