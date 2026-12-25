import AlgebraicLifting.Core.F64Hull

/-! Mixed area by polarization of Lebesgue area. The removed corner is
one half of a square, by reflection across its center. -/

noncomputable section
namespace AlgebraicLifting.Core.F64
open Set MeasureTheory
open scoped Pointwise

def corner : Set (ℝ × ℝ) := square 42 44 ∩ {p | 86 ≤ p.1 + p.2}

def lower : Set (ℝ × ℝ) := square 42 44 ∩ {p | p.1 + p.2 ≤ 86}

theorem square_area (a b : ℝ) (hab : a ≤ b) :
    volume.real (square a b) = (b - a) ^ 2 := by
  rw [Measure.real, square, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), pow_two]

theorem square_finite (a b : ℝ) : volume (square a b) ≠ ⊤ :=
  (isCompact_Icc.prod isCompact_Icc).measure_ne_top

theorem boundary_null : volume {p : ℝ × ℝ | p.1 + p.2 = 86} = 0 := by
  rw [Measure.volume_eq_prod]
  refine Measure.measure_prod_null_of_ae_null
    (measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const) ?_
  apply Filter.Eventually.of_forall
  intro x
  have he : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 86} = {86 - x} := by
    ext y
    simp only [mem_preimage, mem_ofPred, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  change volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 86}) = 0
  rw [he, measure_singleton]

theorem corner_measurable : MeasurableSet corner :=
  (measurableSet_Icc.prod measurableSet_Icc).inter
    (measurableSet_le measurable_const (measurable_fst.add measurable_snd))

theorem corner_union (s : Set (ℝ × ℝ)) (hs : volume s ≠ ⊤)
    (hle : ∀ p ∈ s, p.1 + p.2 ≤ 86) :
    volume.real (s ∪ corner) = volume.real s + volume.real corner := by
  refine measureReal_union₀ corner_measurable.nullMeasurableSet ?_ hs
    (measure_ne_top_of_subset inter_subset_left (square_finite 42 44))
  exact measure_mono_null (fun p hp => le_antisymm (hle p hp.1) hp.2.2) boundary_null

theorem reflected_area : volume.real lower = volume.real corner := by
  have href : (fun p : ℝ × ℝ => (86,86) - p) ⁻¹' corner = lower := by
    ext p
    simp only [mem_preimage, corner, lower, square, mem_inter_iff, mem_prod, mem_Icc,
      mem_ofPred, Prod.fst_sub, Prod.snd_sub]
    grind
  have h := (volume.measurePreserving_sub_left ((86,86) : ℝ × ℝ)).measure_preimage
    corner_measurable.nullMeasurableSet
  rw [href] at h
  rw [Measure.real, Measure.real, h]

theorem corner_area : volume.real corner = 2 := by
  have hu : lower ∪ corner = square 42 44 := by
    ext p
    simp only [lower, corner, mem_union, mem_inter_iff, mem_ofPred]
    grind
  have h := corner_union lower (measure_ne_top_of_subset inter_subset_left (square_finite 42 44))
    (fun _ hp => hp.2)
  rw [hu, square_area _ _ (by norm_num), reflected_area] at h
  linarith

theorem pentagon_area : volume.real pentagon = 42 ^ 2 + 4 * 42 + 2 := by
  have hu : pentagon ∪ corner = square 0 44 := by
    ext p
    simp only [pentagon, corner, square, mem_union, mem_inter_iff, mem_ofPred, mem_prod, mem_Icc]
    grind
  have h := corner_union pentagon (measure_ne_top_of_subset inter_subset_left (square_finite 0 44))
    (fun _ hp => hp.2)
  rw [hu, square_area _ _ (by norm_num), corner_area] at h
  linarith

theorem double_pentagon : pentagon + pentagon = (2 : ℝ) • pentagon := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    refine ⟨midpoint ℝ x y, convex_pentagon.midpoint_mem hx hy, ?_⟩
    change (2 : ℝ) • midpoint ℝ x y = x + y
    rw [midpoint_eq_smul_add, smul_smul, mul_invOf_self, one_smul]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x,hx,x,hx,(two_smul ℝ x).symm⟩

def mixedVolume (P Q : MvPolynomial (Fin 2) K) :=
  volume.real (newton P + newton Q) - volume.real (newton P) - volume.real (newton Q)

theorem mixed_volume : mixedVolume (poly 0 1) (poly 1 0) = 3868 := by
  have hd : volume.real ((2 : ℝ) • pentagon) = 4 * volume.real pentagon := by
    rw [Measure.real, Measure.real, Measure.addHaar_smul_of_nonneg _ (by norm_num),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Module.finrank_prod]
    norm_num
  rw [mixedVolume, newton_eq 0 1 (by decide), newton_eq 1 0 (by decide),
    double_pentagon, hd, pentagon_area]
  norm_num

end AlgebraicLifting.Core.F64
