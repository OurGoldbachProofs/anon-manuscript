import AlgebraicLifting.Ehrhart.BMCuts

/-! Volume roots and strict growth of nonempty proper cuts by interpolation. -/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Ehrhart
namespace Brunn
open MeasureTheory Set Filter Topology
open scoped Pointwise
variable {ι : Type} [Fintype ι]
variable {P Q : Set (ι → ℝ)} {L : (ι → ℝ) →L[ℝ] ℝ}

def radius (P : Set (ι → ℝ)) := volume.real P ^ (Fintype.card ι : ℝ)⁻¹

theorem radius_nonneg (P : Set (ι → ℝ)) : 0 ≤ radius P :=
  Real.rpow_nonneg measureReal_nonneg _

theorem radius_pos (h : 0 < volume.real P) : 0 < radius P :=
  Real.rpow_pos_of_pos h _

theorem nonempty (h : 0 < volume.real P) : P.Nonempty := by
  by_contra! he
  rw [he,measureReal_empty] at h
  exact lt_irrefl _ h

variable [Nonempty ι]

theorem radius_pow (P : Set (ι → ℝ)) : radius P ^ Fintype.card ι = volume.real P :=
  Real.rpow_inv_natCast_pow measureReal_nonneg Fintype.card_ne_zero

theorem radius_le : radius P ≤ radius Q ↔ volume.real P ≤ volume.real Q :=
  Real.rpow_le_rpow_iff measureReal_nonneg measureReal_nonneg
    (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))

theorem radius_le_iff {t : ℝ} (ht : 0 ≤ t) :
    t ≤ radius P ↔ t ^ Fintype.card ι ≤ volume.real P := by
  rw [← radius_pow P,pow_le_pow_iff_left₀ ht (radius_nonneg P) Fintype.card_ne_zero]

theorem radius_eq {t : ℝ} (ht : 0 ≤ t) (he : volume.real P = t ^ Fintype.card ι) :
    radius P = t := by
  rw [radius,he,Real.pow_rpow_inv_natCast ht Fintype.card_ne_zero]

theorem radius_one (h : volume.real P = 1) : radius P = 1 :=
  radius_eq zero_le_one (by rw [h,one_pow])

theorem radius_smul {a : ℝ} (ha : 0 ≤ a) (P : Set (ι → ℝ)) :
    radius (a • P) = a * radius P := by
  rw [radius,MixedVolume.volume_dilate P ha,Real.mul_rpow (pow_nonneg ha _) measureReal_nonneg,
    Real.pow_rpow_inv_natCast ha Fintype.card_ne_zero,radius]

theorem radius_add (p : IsCompact P) (q : IsCompact Q) (hp : P.Nonempty) (hq : Q.Nonempty) :
    radius P + radius Q ≤ radius (P + Q) := by
  simpa only [radius,one_div] using Convex.brunn_minkowski p q hp hq

theorem radius_sum_subset {R : Set (ι → ℝ)} (p : IsCompact P) (q : IsCompact Q)
    (hp : P.Nonempty) (hq : Q.Nonempty) (r : IsCompact R) (h : P + Q ⊆ R) :
    radius P + radius Q ≤ radius R :=
  (radius_add p q hp hq).trans (radius_le.mpr (measureReal_mono h r.measure_ne_top))

/-- Even when the first cut is a singleton, the interpolation has positive volume. -/
theorem mass_strict (p : IsCompact P) (cp : Convex ℝ P) {s t : ℝ}
    (h : s < t) (hs : (lower L P s).Nonempty) (hm : mass L P s < volume.real P) :
    mass L P s < mass L P t := by
  obtain ⟨M,hM⟩ := (p.image L.continuous).bddAbove
  have hε : ∀ᶠ b : ℝ in 𝓝[>] 0, (1-b)*s+b*M < t ∧ b < 1 := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact ((show ContinuousAt (fun b : ℝ => (1-b)*s+b*M) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using h)).and (eventually_lt_nhds zero_lt_one)
  obtain ⟨b,⟨hb,hb'⟩,hb₀⟩ := (hε.and (show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from
    self_mem_nhdsWithin)).exists
  have ha₀ : 0 ≤ 1-b := sub_nonneg.mpr hb'.le
  have hsub : (1-b) • lower L P s + b • P ⊆ lower L P t := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    refine ⟨cp hx.1 hy ha₀ hb₀.le (by ring),?_⟩
    change L ((1-b) • x + b • y) ≤ t
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha₀)
      (mul_le_mul_of_nonneg_left (hM (mem_image_of_mem _ hy)) hb₀.le)).trans hb.le
  have H := radius_sum_subset ((compact_lower p L s).smul (1-b)) (p.smul b) (hs.image _)
    ((hs.mono inter_subset_left).image _) (compact_lower p L t) hsub
  rw [radius_smul ha₀,radius_smul hb₀.le] at H
  have lt : radius (lower L P s) < radius P := lt_of_not_ge (fun h => hm.not_ge (radius_le.mp h))
  apply lt_of_not_ge
  intro e
  have h' : radius (lower L P t) ≤ radius (lower L P s) := radius_le.mpr e
  linarith only [H,h',mul_pos hb₀ (sub_pos.mpr lt)]

theorem mass_pos (p : IsCompact P) (cp : Convex ℝ P) (hp : 0 < volume.real P)
    {x : ι → ℝ} (hx : x ∈ P) {t : ℝ} (ht : L x < t) : 0 < mass L P t := by
  by_cases h : mass L P (L x) < volume.real P
  · exact lt_of_le_of_lt measureReal_nonneg (mass_strict p cp ht ⟨x,hx,le_refl (L x)⟩ h)
  exact hp.trans_le ((le_of_not_gt h).trans (mass_mono p L ht.le))

end Brunn
end AlgebraicLifting.Ehrhart
