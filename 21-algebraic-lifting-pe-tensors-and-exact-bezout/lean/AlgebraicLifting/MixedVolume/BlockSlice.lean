import AlgebraicLifting.MixedVolume.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.MeasureTheory.Measure.Prod

/-! # Adding a unit segment in the direction of the first axis

By slicing a compact convex set along a coordinate, its volume increase
is exactly the volume of its projection. This remains valid when the
set has empty interior. -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open MeasureTheory Set
open scoped Pointwise ENNReal
variable {n : ℕ}

theorem slice_unit (a : ℝ) (Q : Set (ℝ × (Fin n → ℝ)))
    (hc : IsCompact Q) (hv : Convex ℝ Q) (y : Fin n → ℝ) :
    volume ((fun x => (x, y)) ⁻¹' (Icc a (a + 1) ×ˢ {0} + Q)) =
      volume ((fun x => (x, y)) ⁻¹' Q) + (Prod.snd '' Q).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y := by
  let K := (fun x => (x, y)) ⁻¹' Q
  have he : (fun x => (x, y)) ⁻¹' (Icc a (a + 1) ×ˢ {0} + Q) = Icc a (a + 1) + K := by
    ext x
    constructor
    · rintro ⟨⟨t, z⟩, ⟨ht, hz⟩, ⟨u, v⟩, h, hx⟩
      change z = 0 at hz
      subst z
      have hy : v = y := by simpa using congrArg Prod.snd hx
      subst v
      exact ⟨t, ht, u, h, congrArg Prod.fst hx⟩
    · rintro ⟨t, ht, u, h, rfl⟩
      exact ⟨(t, 0), ⟨ht, rfl⟩, (u, y), h, Prod.ext rfl (zero_add _)⟩
  rw [he]
  have hn : K.Nonempty ↔ y ∈ Prod.snd '' Q := by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨(x, y), hx, rfl⟩
    · rintro ⟨⟨x, y⟩, hx, rfl⟩
      exact ⟨x, hx⟩
  change volume _ = volume K + _
  by_cases h : K.Nonempty
  · rw [indicator_of_mem (hn.mp h), Pi.one_apply]
    have hck : IsCompact K :=
      (hc.image continuous_fst).of_isClosed_subset (hc.isClosed.preimage (by fun_prop))
        (fun x hx => ⟨(x, y), hx, rfl⟩)
    have hvk : Convex ℝ K := by
      intro x hx z hz b c hb hc hbc
      have hh := hv (x := (x, y)) hx (y := (z, y)) hz hb hc hbc
      have eq : b • (x, y) + c • (z, y) = (b • x + c • z, y) :=
        Prod.ext rfl (by simp [← add_smul, hbc])
      rw [eq] at hh
      exact hh
    have hk := eq_Icc_of_connected_compact (hvk.isConnected h) hck
    have hle := nonempty_Icc.mp (hk ▸ h : (Icc (sInf K) (sSup K)).Nonempty)
    rw [hk, Icc_add_Icc (by linarith) hle, Real.volume_Icc, Real.volume_Icc,
      show a + 1 + sSup K - (a + sInf K) = sSup K - sInf K + 1 by ring,
      ENNReal.ofReal_add (sub_nonneg.mpr hle) zero_le_one, ENNReal.ofReal_one]
  rw [indicator_of_notMem (mt hn.mpr h), not_nonempty_iff_eq_empty.mp h]
  simp

theorem volume_unit_prod (a : ℝ) (Q : Set (ℝ × (Fin n → ℝ)))
    (hc : IsCompact Q) (hv : Convex ℝ Q) :
    volume.real (Icc a (a + 1) ×ˢ {0} + Q) =
      volume.real Q + volume.real (Prod.snd '' Q) := by
  have hp := hc.image continuous_snd
  have hs : IsCompact (Icc a (a + 1) ×ˢ {0} + Q) :=
    (isCompact_Icc.prod isCompact_singleton).add hc
  have hm : volume (Icc a (a + 1) ×ˢ {0} + Q) = volume Q + volume (Prod.snd '' Q) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hs.measurableSet,
      Measure.prod_apply_symm hc.measurableSet]
    simp_rw [slice_unit a Q hc hv]
    have hi : Measurable ((Prod.snd '' Q).indicator (1 : (Fin n → ℝ) → ℝ≥0∞)) :=
      measurable_const.indicator hp.measurableSet
    rw [lintegral_add_right _ hi,
      lintegral_indicator_one hp.measurableSet]
  rw [Measure.real, hm, ENNReal.toReal_add hc.measure_ne_top hp.measure_ne_top]
  rfl

def splitFirst (n : ℕ) : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ × (Fin n → ℝ) where
  toFun x := (x 0, fun i => x i.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def dropFirst (n : ℕ) : (Fin (n+1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := x i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem volume_splitFirst (Q : Set (Fin (n+1) → ℝ)) :
    volume.real (splitFirst n '' Q) = volume.real Q := by
  let α := fun _ : Fin (n+1) => ℝ
  let e := MeasurableEquiv.piFinSuccAbove α 0
  have he : (⇑(splitFirst n)) = e := by
    funext x
    apply Prod.ext rfl
    funext i
    change x i.succ = x (Fin.succAbove 0 i)
    rw [Fin.zero_succAbove]
  have h := (volume_preserving_piFinSuccAbove α 0).measure_preimage_emb
    e.measurableEmbedding (e '' Q)
  rw [preimage_image_eq _ e.injective] at h
  rw [he]
  exact congrArg ENNReal.toReal h.symm

theorem splitFirst_segment (k : ℕ) :
    splitFirst n '' hull {Pi.single 0 k, Pi.single 0 (k+1)} =
      Icc (k : ℝ) (k + 1) ×ˢ {0} := by
  let L : ℝ →ₗ[ℝ] ℝ × (Fin n → ℝ) :=
    { toFun := fun a => (a, 0)
      map_add' := fun _ _ => Prod.ext rfl (zero_add _).symm
      map_smul' := fun _ _ => Prod.ext rfl (smul_zero _).symm }
  have him (a : ℕ) : splitFirst n (embed (Pi.single 0 a)) = L a := by
    apply Prod.ext
    · simp [splitFirst, embed, L]
    · funext i
      simp [splitFirst, embed, L, Pi.single_eq_of_ne]
  rw [Set.prod_singleton, ← segment_eq_Icc (show (k:ℝ) ≤ k + 1 by linarith), ← convexHull_pair]
  change _ = L '' convexHull ℝ _
  rw [hull, LinearMap.image_convexHull, LinearMap.image_convexHull]
  simp only [Finset.coe_insert, Finset.coe_singleton, image_insert_eq, image_singleton, him,
    Nat.cast_add, Nat.cast_one]

theorem volume_axis (k : ℕ) {Q : Set (Fin (n+1) → ℝ)}
    (hc : IsCompact Q) (hv : Convex ℝ Q) :
    volume.real (hull {Pi.single 0 k, Pi.single 0 (k+1)} + Q) =
      volume.real Q + volume.real (dropFirst n '' Q) := by
  rw [← volume_splitFirst, Set.image_add, splitFirst_segment,
    volume_unit_prod _ _ (hc.image (splitFirst n).continuous_of_finiteDimensional)
      (hv.linear_image _), volume_splitFirst, image_image]
  rfl

end AlgebraicLifting.MixedVolume
