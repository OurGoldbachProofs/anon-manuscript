import AlgebraicLifting.MixedVolume.VolumeFinite
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Module.Convex

/-! # Lattice asymptotics with a fixed summand

Dilation makes the extra compact summand fit in any fixed thickening.
In the opposite direction one lattice translate of the original body
suffices. Both arguments also work when its interior is empty.
-/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open scoped Pointwise
open MeasureTheory Filter Topology Metric Set
variable {ι : Type} [Fintype ι]

/-- Reindex a Riemann sum on the rational mesh by natural exponents. -/
theorem latticeGrid (Q : Set (ι → ℝ)) (hp : ∀ x ∈ Q, 0 ≤ x) {N : ℕ} (hN : 0 < N) :
    latticeCount ((N : ℝ) • Q) = Nat.card ↑(Q ∩ (N : ℝ)⁻¹ •
      (Submodule.span ℤ (range (Pi.basisFun ℝ ι)) : Set (ι → ℝ))) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hn : (N : ℝ) ≠ 0 := by positivity
  let f (x : {x : ι → ℕ // embed x ∈ (N : ℝ) • Q}) :
      ↑(Q ∩ (N : ℝ)⁻¹ • (Submodule.span ℤ (range (Pi.basisFun ℝ ι)) : Set (ι → ℝ))) :=
    ⟨(N : ℝ)⁻¹ • embed x.val, (mem_smul_set_iff_inv_smul_mem₀ hn _ _).mp x.property,
      BoxIntegral.unitPartition.mem_smul_span_iff.mpr fun i => by
        refine ⟨(x.val i : ℤ), ?_⟩
        change ((x.val i : ℤ) : ℝ) = (N : ℝ) * ((N : ℝ)⁻¹ * x.val i)
        rw [mul_inv_cancel_left₀ hn, Int.cast_natCast]⟩
  refine Nat.card_eq_of_bijective f ⟨?_, ?_⟩
  · intro x y h
    have he := congrArg (fun z : ι → ℝ => (N : ℝ) • z) (congrArg Subtype.val h)
    change (N : ℝ) • (N : ℝ)⁻¹ • embed x.val = (N : ℝ) • (N : ℝ)⁻¹ • embed y.val at he
    rw [smul_inv_smul₀ hn, smul_inv_smul₀ hn] at he
    exact Subtype.ext (funext fun i => Nat.cast_injective (R := ℝ) (congrFun he i))
  · intro y
    have hex (i : ι) : ∃ a : ℕ, (a : ℝ) = N * y.val i := by
      obtain ⟨a, ha⟩ : ∃ a : ℤ, (a : ℝ) = N * y.val i :=
        BoxIntegral.unitPartition.mem_smul_span_iff.mp y.property.2 i
      have hpos : 0 ≤ (a : ℝ) := ha.symm ▸ mul_nonneg (Nat.cast_nonneg _) (hp _ y.property.1 i)
      have ha' : 0 ≤ a := by exact_mod_cast hpos
      exact ⟨a.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg ha', ha]⟩
    choose x hx using hex
    have he : embed x = (N : ℝ) • y.val := funext hx
    refine ⟨⟨x, y.val, y.property.1, he.symm⟩, Subtype.ext ?_⟩
    change (N : ℝ)⁻¹ • embed x = y.val
    rw [he, inv_smul_smul₀ hn]

theorem latticeLimit_single (Q : Set (ι → ℝ)) (hQ : IsCompact Q) (hc : Convex ℝ Q)
    (hp : ∀ x ∈ Q, 0 ≤ x) :
    Tendsto (fun N : ℕ => (latticeCount ((N : ℝ) • Q) : ℝ) / (N : ℝ)^Fintype.card ι)
      atTop (𝓝 (volume.real Q)) := by
  refine (tendsto_card_div_pow_atTop_volume Q hQ.isBounded hQ.measurableSet
    (hc.addHaar_frontier volume)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [latticeGrid _ hp hN]

theorem lattice_translate_le (B Q : Set (ι → ℝ)) (hB : IsCompact B) (hQ : IsCompact Q)
    (hb : ∃ x : ι → ℕ, embed x ∈ B) :
    latticeCount Q ≤ latticeCount (B + Q) := by
  obtain ⟨x, hx⟩ := hb
  have := latticeFinite (hB.add hQ)
  let f (y : {y : ι → ℕ // embed y ∈ Q}) : {z : ι → ℕ // embed z ∈ B + Q} :=
    ⟨x + y.val, embed x, hx, embed y.val, y.property, by ext; simp [embed]⟩
  exact Nat.card_le_card_of_injective f fun _ _ h =>
    Subtype.ext (add_left_cancel (congrArg Subtype.val h))

theorem lattice_thickening_le (B Q : Set (ι → ℝ)) (hB : IsCompact B) (hQ : IsCompact Q)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, latticeCount (B + (N : ℝ) • Q) ≤
      latticeCount ((N : ℝ) • (cthickening r Q ∩ Ici 0)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hB.isBounded
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (C / r))] with N hN hNr
  have hn : 0 < (N : ℝ) := by positivity
  apply Nat.card_mono (s := {x : ι → ℕ | embed x ∈ B + (N : ℝ) • Q})
    (t := {x : ι → ℕ | embed x ∈ (N : ℝ) • (cthickening r Q ∩ Ici 0)})
    (latticeFinite ((hQ.cthickening.inter_right isClosed_Ici).smul _))
  intro x hx
  apply (mem_smul_set_iff_inv_smul_mem₀ hn.ne' _ _).mpr
  refine ⟨?_, fun i => show 0 ≤ (N : ℝ)⁻¹ * (x i : ℝ) by positivity⟩
  obtain ⟨b, hb, _, ⟨y, hy, rfl⟩, he⟩ := hx
  apply mem_cthickening_of_dist_le _ y _ _ hy
  rw [← he, smul_add, inv_smul_smul₀ hn.ne', dist_eq_norm, add_sub_cancel_right,
    norm_smul, norm_inv, Real.norm_of_nonneg hn.le, inv_mul_le_iff₀ hn]
  exact (hC b hb).trans ((div_le_iff₀ hr).mp hNr)

/-- A compact additive offset containing one lattice point does not
change the leading coefficient of the lattice count. -/
theorem latticeLimit (B Q : Set (ι → ℝ)) (hB : IsCompact B) (hQ : IsCompact Q)
    (hc : Convex ℝ Q) (hb : ∃ x : ι → ℕ, embed x ∈ B) (hp : ∀ x ∈ Q, 0 ≤ x) :
    Tendsto (fun N : ℕ => (latticeCount (B + (N : ℝ) • Q) : ℝ) / (N : ℝ)^Fintype.card ι)
      atTop (𝓝 (volume.real Q)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [(latticeLimit_single Q hQ hc hp).eventually (lt_mem_nhds ha)] with N hN
    exact lt_of_lt_of_le hN (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (lattice_translate_le _ _ hB (hQ.smul _) hb)) (by positivity))
  · intro a ha
    have hv : Tendsto (fun r => volume.real (cthickening r Q)) (𝓝[>] 0)
        (𝓝 (volume.real Q)) :=
      ((ENNReal.tendsto_toReal hQ.measure_ne_top).comp
        (tendsto_measure_cthickening_of_isCompact hQ)).mono_left nhdsWithin_le_nhds
    obtain ⟨r, hr, hra⟩ := (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t)
      (hv.eventually (gt_mem_nhds ha))).exists
    have hlt : volume.real (cthickening r Q ∩ Ici 0) < a :=
      (measureReal_mono inter_subset_left hQ.cthickening.measure_ne_top).trans_lt hra
    have ht := latticeLimit_single _ (hQ.cthickening.inter_right isClosed_Ici)
      ((hc.cthickening r).inter (convex_Ici _)) (fun _ hx => hx.2)
    filter_upwards [ht.eventually (gt_mem_nhds hlt),
      lattice_thickening_le B Q hB hQ hr] with N hN hle
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle)
      (by positivity)) hN

end AlgebraicLifting.MixedVolume
