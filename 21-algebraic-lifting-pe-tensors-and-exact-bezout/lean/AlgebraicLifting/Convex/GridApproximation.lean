import AlgebraicLifting.MixedVolume.VolumePolarization
import AlgebraicLifting.Convex.VolumeDegree
import AlgebraicLifting.MixedVolume.BlockExamples

/-! Outer approximation by lattice polytopes with a common integer scale. -/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Convex
open MeasureTheory Filter Topology Finset MixedVolume
open scoped Pointwise
variable {ι : Type} [Fintype ι]

open Metric
variable {α : Type} {S : Set (ι → ℝ)}

theorem grid_envelope (h : IsCompact S) (c : Convex ℝ S) (ne : S.Nonempty)
    (p : ∀ x ∈ S, 0 ≤ x) :
    ∃ P : MixedVolume.Poly ι, S ⊆ P.body ∧ P.body ⊆ S + Set.Icc (-1) 1 := by
  classical
  let C : Set (ι → ℝ) := Set.Icc (-1) 0
  let L := {x : ι → ℕ | embed x ∈ S + C}
  have hf : L.Finite := Set.finite_coe_iff.mp (latticeFinite (h.add isCompact_Icc))
  let d : ι → ℕ := 1
  obtain ⟨U,hu,he⟩ := blockPoly_hull id d
  rw [blockPoly_box,show embed d = 1 by ext; simp [embed,d]] at he
  have cover : S ⊆ hull (hf.toFinset + U) := by
    rw [← blockVertices_add,← he]
    intro x hx
    let v := fun i => ⌊x i⌋₊
    have h₁ : embed v ≤ x := fun i => Nat.floor_le (p _ hx i)
    have h₂ : x ≤ embed v + 1 := fun i => (Nat.lt_floor_add_one (x i)).le
    have hv : v ∈ hf.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨x,hx,embed v - x,
        ⟨by rw [le_sub_iff_add_le]; exact (neg_add_le_iff_le_add.mpr (by rwa [add_comm])),
          sub_nonpos.mpr h₁⟩,add_sub_cancel _ _⟩
    exact ⟨_,hull_mem hv,x - embed v,⟨sub_nonneg.mpr h₁,sub_le_iff_le_add'.mpr h₂⟩,
      add_sub_cancel _ _⟩
  have hv : (hf.toFinset + U).Nonempty := by
    by_contra! he'
    rw [he',hull,coe_empty,Set.image_empty,convexHull_empty] at cover
    exact ne.ne_empty (Set.eq_empty_of_subset_empty cover)
  refine ⟨⟨_,hv⟩,cover,?_⟩
  change hull (hf.toFinset + U) ⊆ _
  rw [← blockVertices_add,← he]
  have hl : hull hf.toFinset ⊆ S + C := by
    apply convexHull_min _ (c.add (convex_Icc ..))
    rintro _ ⟨x,hx,rfl⟩
    exact hf.mem_toFinset.mp hx
  refine (Set.add_subset_add hl Set.Subset.rfl).trans ?_
  rw [add_assoc]
  apply Set.add_subset_add Set.Subset.rfl
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact ⟨hx.1.trans (le_add_of_nonneg_right hy.1), (add_le_of_nonpos_left hx.2).trans hy.2⟩

omit [Fintype ι] in
theorem sum_mono {A B : α → Set (ι → ℝ)} (h : ∀ i, A i ⊆ B i) (s : Finset α) :
    ∑ i ∈ s, A i ⊆ ∑ i ∈ s, B i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi]; exact Set.add_subset_add (h _) ih

theorem envelope_limit (h : IsCompact S) {B : Set (ι → ℝ)} (k : IsCompact B)
    (Q : ℕ → Set (ι → ℝ)) (q : ∀ N, IsCompact (Q N))
    (l : ∀ N : ℕ, (N : ℝ) • S ⊆ Q N)
    (u : ∀ N : ℕ, Q N ⊆ (N : ℝ) • S + B) :
    Tendsto (fun N : ℕ => volume.real (Q N) / (N:ℝ)^Fintype.card ι)
      atTop (𝓝 (volume.real S)) := by
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp k.isBounded
  have ht : Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * C) atTop (𝓝 0) := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul C
      |>.congr' (Eventually.of_forall fun n => mul_comm C _)
  have hv : Tendsto (fun r => volume.real (cthickening r S)) (𝓝 0) (𝓝 (volume.real S)) :=
    (ENNReal.tendsto_toReal h.measure_ne_top).comp (tendsto_measure_cthickening_of_isCompact h)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hv.comp ht)
  · filter_upwards [eventually_gt_atTop 0] with N hN
    rw [le_div_iff₀' (by positivity),← volume_dilate S (Nat.cast_nonneg _)]
    exact measureReal_mono (l N) (q N).measure_ne_top
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hn : 0 < (N:ℝ) := by positivity
  rw [div_eq_inv_mul,← inv_pow,← volume_dilate _ (by positivity : 0 ≤ (N:ℝ)⁻¹)]
  apply measureReal_mono _ h.cthickening.measure_ne_top
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨_,⟨y,hy,rfl⟩,b,hb,rfl⟩ := u N hx
  apply mem_cthickening_of_dist_le _ y _ _ hy
  dsimp only
  rw [smul_add,inv_smul_smul₀ hn.ne',dist_eq_norm,add_sub_cancel_left,norm_smul,
    norm_inv,Real.norm_of_nonneg hn.le]
  exact mul_le_mul_of_nonneg_left (hC _ hb) (by positivity)

end AlgebraicLifting.Convex
