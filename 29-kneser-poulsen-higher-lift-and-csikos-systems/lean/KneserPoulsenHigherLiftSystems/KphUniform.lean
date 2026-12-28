import KneserPoulsenHigherLiftSystems.KphPacking

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Ratio

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E]

omit [Fintype ι] [BorelSpace E] in
theorem inter_fin [ProperSpace E] (μ : MeasureTheory.Measure E)
    [MeasureTheory.IsFiniteMeasureOnCompacts μ] (p : ι → E) (r : ι → ℝ) :
    μ (⋂ i, Metric.closedBall (p i) (r i)) ≠ ⊤ := by
  obtain ⟨j⟩ := (inferInstance : Nonempty ι)
  exact (lt_of_le_of_lt (MeasureTheory.measure_mono
    (Set.iInter_subset (fun i => Metric.closedBall (p i) (r i)) j))
      MeasureTheory.measure_closedBall_lt_top).ne

theorem intersection_bound [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : MeasureTheory.Measure E) [MeasureTheory.Measure.IsAddHaarMeasure μ]
    {p q : ι → E} {r : ι → ℝ} {l : ℝ}
    (hl : Small (Module.finrank ℝ E) l) (hr : ∀ i, 0 < r i)
    (hq : ∀ i j, dist (q i) (q j) ≤ l * dist (p i) (p j)) :
    μ.real (⋂ i, Metric.closedBall (p i) (r i)) ≤
      μ.real (⋂ i, Metric.closedBall (q i) (r i)) := by
  classical
  obtain ⟨i,-,hi⟩ := Finset.univ.exists_min_image r Finset.univ_nonempty
  let F := Finset.univ.filter fun k => r k - r i ≤ dist (q i) (q k)
  have hh : i ∈ F := by simp [F]
  obtain ⟨j,hj,hm⟩ := F.exists_max_image (fun k => dist (p i) (p k)) ⟨i,hh⟩
  have hb := (Finset.mem_filter.mp hj).2.trans (hq i j)
  have hs : |r j-r i| ≤ l * dist (p i) (p j) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hi j (Finset.mem_univ _)))]
    exact hb
  have sub : (⋂ k, Metric.closedBall (p k) (r k)) ⊆
      Metric.closedBall (p i) (r i) ∩ Metric.closedBall (p j) (r j) :=
    fun _ h => ⟨Set.mem_iInter.mp h i,Set.mem_iInter.mp h j⟩
  by_cases h : dist (p i) (p j) ≤ 3*r i
  · have ha := (pair μ hl (hr i) h hs).2
    rw [← at_center μ (q i)] at ha
    refine (MeasureTheory.measureReal_mono sub
      (lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_left)
        MeasureTheory.measure_closedBall_lt_top).ne).trans
      (ha.trans (MeasureTheory.measureReal_mono ?_ (inter_fin μ q r)))
    apply Set.subset_iInter
    intro k
    apply Metric.closedBall_subset_closedBall'
    by_cases hk : r k - r i ≤ dist (q i) (q k)
    · have hd := mul_le_mul_of_nonneg_left
        (hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)) hl.1
      linarith only [hd,hq i k,hi k (Finset.mem_univ _),dist_nonneg (x := q i) (y := q k)]
    · linarith only [hk,mul_nonneg hl.1 (dist_nonneg (x := p i) (y := p j))]
  · have hsep : r i + r j < dist (p i) (p j) := by
      linarith only [h,hb,mul_le_mul_of_nonneg_right hl.le
        (dist_nonneg (x := p i) (y := p j)),hr i]
    have eq := Set.disjoint_iff_inter_eq_empty.mp (Metric.closedBall_disjoint_closedBall hsep)
    rw [eq] at sub
    rw [Set.eq_empty_of_subset_empty sub,MeasureTheory.measureReal_empty]
    exact MeasureTheory.measureReal_nonneg

def threshold (n : ℕ) : ℝ := 1/(256*8^n)

theorem at_threshold (n : ℕ) : Small n (threshold n) := by
  unfold Small threshold
  constructor
  · positivity
  · field_simp
    exact le_rfl

/-- Simultaneous comparison for entirely arbitrary positive radii. -/
theorem uniform [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : MeasureTheory.Measure E) [MeasureTheory.Measure.IsAddHaarMeasure μ]
    {p q : ι → E} {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hq : ∀ i j, dist (q i) (q j) ≤ threshold (Module.finrank ℝ E) * dist (p i) (p j)) :
    μ (⋃ i, Metric.closedBall (q i) (r i)) ≤ μ (⋃ i, Metric.closedBall (p i) (r i)) ∧
    μ (⋂ i, Metric.closedBall (p i) (r i)) ≤ μ (⋂ i, Metric.closedBall (q i) (r i)) := by
  have fin (v : ι → E) : μ (⋃ i, Metric.closedBall (v i) (r i)) ≠ ⊤ :=
    (isCompact_iUnion (fun i => isCompact_closedBall (v i) (r i))).measure_lt_top.ne
  exact ⟨(ENNReal.toReal_le_toReal (fin q) (fin p)).mp
      (union_bound μ (at_threshold _) hr hq),
    (ENNReal.toReal_le_toReal (inter_fin μ p r) (inter_fin μ q r)).mp
      (intersection_bound μ (at_threshold _) hr hq)⟩

end Ratio

end KneserPoulsenHigherLiftSystems
