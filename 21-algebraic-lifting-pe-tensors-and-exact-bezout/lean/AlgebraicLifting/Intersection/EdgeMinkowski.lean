import AlgebraicLifting.Intersection.EdgeBonnesen
import AlgebraicLifting.Intersection.EdgeFormula
import AlgebraicLifting.MixedVolume.VolumePlanar

/-! # Minkowski's first inequality in dimension two -/

noncomputable section
namespace AlgebraicLifting.Intersection.Edge
open scoped Pointwise
open Set MeasureTheory

open Sections
variable {P Q : Set (ℝ × ℝ)}

theorem area_estimate {A B C H K : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hH : 0 < H) (hK : 0 < K) (hc : A/H + B/K ≤ C/(H+K)) :
    0 ≤ C-A-B ∧ 4*A*B ≤ (C-A-B)^2 := by
  have h₁ : A*K/H + B*H/K ≤ C-A-B := by
    calc
      _ = (A/H + B/K)*(H+K) - A - B := by field_simp; ring
      _ ≤ _ := by linarith only [(le_div_iff₀ (add_pos hH hK)).mp hc]
  have h₂ : 0 ≤ A*K/H + B*H/K := by positivity
  refine ⟨h₂.trans h₁, le_trans ?_ (pow_le_pow_left₀ h₂ h₁ 2)⟩
  have h₃ : (A*K/H + B*H/K)^2 = (A*K/H - B*H/K)^2 + 4*A*B := by
    field_simp
    ring
  rw [h₃]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem positive_area_estimate (h : IsCompact P) (c : Convex ℝ P)
    (k : IsCompact Q) (d : Convex ℝ Q) (hp : 0 < volume.real P) (hq : 0 < volume.real Q) :
    0 ≤ volume.real (P+Q) - volume.real P - volume.real Q ∧
    4 * volume.real P * volume.real Q ≤
      (volume.real (P+Q) - volume.real P - volume.real Q)^2 := by
  obtain ⟨H,hH,hb⟩ := best_exists h hp
  obtain ⟨K,hK,kb⟩ := best_exists k hq
  exact area_estimate hp.le hq.le hH hK (bonnesen h c k d hH hb hK kb)

/-- No regularity or lattice hypotheses beyond compact planar convexity. -/
theorem planar_minkowski (h : IsCompact P) (c : Convex ℝ P)
    (k : IsCompact Q) (d : Convex ℝ Q) :
    4 * volume.real P * volume.real Q ≤
      (volume.real (P+Q) - volume.real P - volume.real Q)^2 := by
  rcases (measureReal_nonneg (μ := volume) (s := P)).eq_or_lt with hp|hp
  · rw [← hp, mul_zero, zero_mul]; exact sq_nonneg _
  rcases (measureReal_nonneg (μ := volume) (s := Q)).eq_or_lt with hq|hq
  · rw [← hq, mul_zero]; exact sq_nonneg _
  exact (positive_area_estimate h c k d hp hq).2

theorem area_add_le (h : IsCompact P) (k : IsCompact Q) (hn : P.Nonempty) :
    volume.real Q ≤ volume.real (P+Q) := by
  let : Measure.IsAddLeftInvariant (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  obtain ⟨p,hp⟩ := hn
  have ht : volume.real ({p} + Q) ≤ volume.real (P+Q) :=
    measureReal_mono (add_subset_add_right (singleton_subset_iff.mpr hp)) (h.add k).measure_ne_top
  rw [singleton_add, image_add_left, Measure.real, measure_preimage_add] at ht
  exact ht

theorem planar_brunn_minkowski (h : IsCompact P) (c : Convex ℝ P) (n : P.Nonempty)
    (k : IsCompact Q) (d : Convex ℝ Q) (m : Q.Nonempty) :
    Real.sqrt (volume.real P) + Real.sqrt (volume.real Q) ≤ Real.sqrt (volume.real (P+Q)) := by
  have hp := measureReal_nonneg (μ := volume) (s := P)
  have hq := measureReal_nonneg (μ := volume) (s := Q)
  rcases hp.eq_or_lt with ep|ep
  · rw [← ep, Real.sqrt_zero, zero_add]
    exact Real.sqrt_le_sqrt (area_add_le h k n)
  rcases hq.eq_or_lt with eq|eq
  · rw [← eq, Real.sqrt_zero, add_zero, add_comm P Q]
    exact Real.sqrt_le_sqrt (area_add_le k h m)
  obtain ⟨ha,hb⟩ := positive_area_estimate h c k d ep eq
  have hc := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_sq ha, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
    show Real.sqrt 4 = 2 by norm_num] at hc
  apply Real.le_sqrt_of_sq_le
  rw [add_sq, Real.sq_sqrt hp, Real.sq_sqrt hq]
  linarith

theorem Polygon.minkowski (P Q : Polygon) :
    4 * volume.real P.body * volume.real Q.body ≤ P.mixedArea Q ^ 2 :=
  planar_minkowski (Pick.compact_hull _) (Pick.convex_hull _)
    (Pick.compact_hull _) (Pick.convex_hull _)

theorem mixedVolume_minkowski (R : Fin 2 → Set (Fin 2 → ℝ))
    (h : ∀ i, IsCompact (R i)) (c : ∀ i, Convex ℝ (R i)) :
    4 * volume.real (R 0) * volume.real (R 1) ≤ MixedVolume.mixedVolume R ^ 2 := by
  let L := LinearEquiv.finTwoArrow ℝ ℝ
  have k (i : Fin 2) : IsCompact (L '' R i) :=
    (h i).image L.toLinearMap.continuous_of_finiteDimensional
  have d (i : Fin 2) : Convex ℝ (L '' R i) := (c i).linear_image L.toLinearMap
  rw [MixedVolume.mixedVolume_planar, MixedVolume.volume_pair (R 0),
    MixedVolume.volume_pair (R 1), MixedVolume.volume_pair (R 0 + R 1), Set.image_add]
  exact planar_minkowski (k 0) (d 0) (k 1) (d 1)

end AlgebraicLifting.Intersection.Edge
