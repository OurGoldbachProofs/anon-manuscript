import AlgebraicLifting.MixedVolume.BlockCoefficient
import AlgebraicLifting.MixedVolume.BlockGeometry
import AlgebraicLifting.MixedVolume.VolumeLimit

/-! # Mixed volume of products of coordinate simplices

The lattice count factors along blocks. A scaled version of the ordinary
simplex limit then identifies the exact Euclidean volume. Polarization
and counting permutations by their block labels give the coefficient. -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open Finset MeasureTheory Filter Topology Core.Simplex
open scoped Pointwise
variable {ι β : Type} [Fintype ι] [DecidableEq β]

theorem mem_blockPoly_iff (τ : ι → β) (d : β → ℕ) (x : ι → ℕ) :
    embed x ∈ blockPoly τ d ↔ ∀ j, ∑ i : {i // τ i = j}, x i ≤ d j := by
  have hp : 0 ≤ embed x := fun i => Nat.cast_nonneg _
  simp only [blockPoly, Set.mem_ofPred_eq, hp, true_and]
  simp only [embed, ← Nat.cast_sum, Nat.cast_le]

def blockLatticeEquiv (τ : ι → β) (d : β → ℕ) :
    {x : ι → ℕ // embed x ∈ blockPoly τ d} ≃
      ((j : β) → Points (fun _ : {i // τ i = j} => 1) (d j)) := by
  refine {  toFun := fun x j => ⟨fun i => x.val i, ?_⟩
            invFun := fun p => ⟨fun i => (p (τ i)).val ⟨i, rfl⟩, ?_⟩
            left_inv := fun x => rfl
            right_inv := ?_ }
  · simpa only [mul_one] using (mem_blockPoly_iff τ d x.val).mp x.property j
  · rw [mem_blockPoly_iff]
    intro j
    have he (i : {i // τ i = j}) : (p (τ i)).val ⟨i, rfl⟩ = (p j).val i := by
      rcases i with ⟨k, rfl⟩
      rfl
    simp_rw [he]
    simpa only [mul_one] using (p j).property
  · intro p
    funext j
    apply Subtype.ext
    funext i
    rcases i with ⟨k, rfl⟩
    rfl

theorem scaledSimplexLimit (α : Type) [Fintype α] (d : ℕ) :
    Tendsto (fun N : ℕ => (count (fun _ : α => 1) (N * d) : ℝ) / (N : ℝ)^Fintype.card α)
      atTop (𝓝 ((d : ℝ)^Fintype.card α / ((Fintype.card α).factorial : ℝ))) := by
  by_cases hd : d = 0
  · by_cases hm : Fintype.card α = 0
    · simp [hd, hm, ordinary]
    simp only [hd, mul_zero, Nat.cast_zero, zero_pow hm, zero_div]
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hm).comp tendsto_natCast_atTop_atTop)
  have ht : Tendsto (fun N : ℕ => N * d) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hd)) tendsto_id
  have h := ((ordinary_limit (ι := α) 0).comp ht).mul_const ((d : ℝ)^Fintype.card α)
  rw [one_div, inv_mul_eq_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [Function.comp_apply, add_zero, Nat.cast_mul, mul_pow]
  field_simp

variable [Fintype β]

theorem blockLatticeCount (τ : ι → β) (d : β → ℕ) :
    latticeCount (blockPoly τ d) =
      ∏ j, count (fun _ : {i // τ i = j} => 1) (d j) := by
  rw [latticeCount, Nat.card_congr (blockLatticeEquiv τ d), Nat.card_pi]
  rfl

omit [Fintype β] in
theorem blockPoly_scale (τ : ι → β) (d : β → ℕ) {N : ℕ} (hN : 0 < N) :
    (N : ℝ) • blockPoly τ d = blockPoly τ (fun j => N * d j) := by
  ext x
  have hn : 0 < (N : ℝ) := by positivity
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hn.ne']
  have hp : 0 ≤ (N : ℝ)⁻¹ • x ↔ 0 ≤ x := by
    constructor
    · intro h i
      exact nonneg_of_mul_nonneg_right (show 0 ≤ (N : ℝ)⁻¹ * x i from h i) (inv_pos.mpr hn)
    · exact fun h => smul_nonneg (inv_nonneg.mpr hn.le) h
  simp only [blockPoly, Set.mem_ofPred_eq, hp, Pi.smul_apply, smul_eq_mul, ← mul_sum,
    inv_mul_le_iff₀ hn, Nat.cast_mul]

theorem blockPowers_sum (τ : ι → β) : ∑ j, blockPowers τ j = Fintype.card ι := by
  simp only [blockPowers_apply, ← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv τ)

/-- Exact Euclidean volume, including empty and zero-degree blocks. -/
theorem blockVolume (τ : ι → β) (d : β → ℕ) :
    MeasureTheory.volume.real (blockPoly τ d) =
      ∏ j, (d j : ℝ)^(blockPowers τ j) / ((blockPowers τ j).factorial : ℝ) := by
  refine tendsto_nhds_unique (latticeLimit_single _ (blockPoly_compact τ d)
    (blockPoly_convex τ d) (fun _ hx => hx.1)) ?_
  let f := fun j (N : ℕ) =>
    (count (fun _ : {i // τ i = j} => 1) (N * d j) : ℝ) / (N : ℝ)^blockPowers τ j
  have ht (j) (_ : j ∈ univ) : Tendsto (f j) atTop
      (𝓝 ((d j : ℝ)^blockPowers τ j / ((blockPowers τ j).factorial : ℝ))) := by
    simp only [f, blockPowers_apply]
    exact scaledSimplexLimit _ _
  apply (tendsto_finsetProd univ ht).congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [blockPoly_scale τ d hN, blockLatticeCount, Nat.cast_prod, f, prod_div_distrib,
    prod_pow_eq_pow_sum, blockPowers_sum]

theorem blockVolumeSum (τ : ι → β) (d : ι → β → ℕ) (s : Finset ι) :
    MeasureTheory.volume.real (∑ i ∈ s, blockPoly τ (d i)) =
      (∏ k, ∑ i ∈ s, (d i (τ k) : ℝ)) / ∏ j, ((blockPowers τ j).factorial : ℝ) := by
  rw [blockPoly_sum, blockVolume, prod_div_distrib,
    ← Fintype.prod_fiberwise τ (fun k => ∑ i ∈ s, (d i (τ k) : ℝ))]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  have he (i : {i // τ i = j}) : τ i = j := i.property
  simp only [he, Finset.sum_apply, Nat.cast_sum, prod_const, card_univ, blockPowers_apply]

/-- Multihomogeneous Bézout number as the normalized mixed volume of
products of dilated simplices. -/
theorem mixedVolume_blocks (τ : ι → β) (d : ι → β → ℕ) :
    mixedVolume (fun i => blockPoly τ (d i)) = (multihomCoeff τ d : ℝ) := by
  classical
  unfold mixedVolume
  simp_rw [blockVolumeSum, ← mul_div_assoc]
  rw [← sum_div, polarizeRows (fun i k => (d i (τ k) : ℝ))]
  have hne : (∏ j, ((blockPowers τ j).factorial : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_iff hne]
  exact_mod_cast permBlockSum τ d

end AlgebraicLifting.MixedVolume
