import KneserPoulsenHigherLiftSystems.KphTransport
import KneserPoulsenHigherLiftSystems.KphAlign
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Transport

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

omit [Fintype ι] in
theorem anchor_vol (p : ι → E) (o : ι) (r : ι → ℝ) :
    MeasureTheory.volume (⋃ i, Metric.closedBall (anchor o p i) (r i)) =
      MeasureTheory.volume (⋃ i, Metric.closedBall (p i) (r i)) ∧
    MeasureTheory.volume (⋂ i, Metric.closedBall (anchor o p i) (r i)) =
      MeasureTheory.volume (⋂ i, Metric.closedBall (p i) (r i)) := by
  have h (i : ι) : Metric.closedBall (anchor o p i) (r i) =
      (fun x => p o+x) ⁻¹' Metric.closedBall (p i) (r i) := by
    ext x
    simp only [Set.mem_preimage,Metric.mem_closedBall,dist_eq_norm,anchor]
    rw [show x - (p i - p o) = p o+x-p i by abel]
  simp only [h,← Set.preimage_iUnion,← Set.preimage_iInter,MeasureTheory.measure_preimage_add,
    and_self]

theorem rotate_vol (p : ι → E) (L : E ≃ₗᵢ[ℝ] E) (r : ι → ℝ) :
    MeasureTheory.volume (⋃ i, Metric.closedBall (L (p i)) (r i)) =
      MeasureTheory.volume (⋃ i, Metric.closedBall (p i) (r i)) ∧
    MeasureTheory.volume (⋂ i, Metric.closedBall (L (p i)) (r i)) =
      MeasureTheory.volume (⋂ i, Metric.closedBall (p i) (r i)) := by
  have h (i : ι) : Metric.closedBall (L (p i)) (r i) =
      L.symm ⁻¹' Metric.closedBall (p i) (r i) :=
    (L.symm.preimage_closedBall (p i) (r i)).symm
  simp only [h,← Set.preimage_iUnion,← Set.preimage_iInter]
  exact ⟨L.symm.measurePreserving.measure_preimage
    (MeasurableSet.iUnion fun i => Metric.isClosed_closedBall.measurableSet).nullMeasurableSet,
    L.symm.measurePreserving.measure_preimage
    (MeasurableSet.iInter fun i => Metric.isClosed_closedBall.measurableSet).nullMeasurableSet⟩

theorem similarity [Nonempty ι] {p q : ι → E} {c : ℝ} {r : ι → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hc : 0 ≤ c) (hu : c ≤ 1)
    (h : ∀ i j, dist (q i) (q j) = c * dist (p i) (p j)) :
    MeasureTheory.volume (⋃ i, Metric.closedBall (q i) (r i)) ≤
      MeasureTheory.volume (⋃ i, Metric.closedBall (p i) (r i)) ∧
    MeasureTheory.volume (⋂ i, Metric.closedBall (p i) (r i)) ≤
      MeasureTheory.volume (⋂ i, Metric.closedBall (q i) (r i)) := by
  obtain ⟨o⟩ := (inferInstance : Nonempty ι)
  obtain ⟨L,hL⟩ := align_similarity o hc h
  have hp := anchor_vol p o r
  have hq := anchor_vol q o r
  have hrot := rotate_vol (anchor o q) L r
  rw [← hp.1,← hp.2,← hq.1,← hq.2,← hrot.1,← hrot.2]
  have eq (i : ι) : L (anchor o q i) = c • anchor o p i := hL i
  simp only [eq]
  exact comparisons _ hr (homothety _ hc hu)

end Transport

end KneserPoulsenHigherLiftSystems
