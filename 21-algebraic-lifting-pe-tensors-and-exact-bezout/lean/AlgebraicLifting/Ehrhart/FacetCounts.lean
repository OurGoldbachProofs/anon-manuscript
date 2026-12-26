import AlgebraicLifting.Ehrhart.FacetSpace

/-! The boundary count is squeezed between sums over open and closed facets.
No regularity assumption is made on the generated edge sublattices. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Ehrhart
open Finset Filter Topology
open scoped Pointwise

open MixedVolume MeasureTheory
variable {ι β : Type} [Fintype ι] [Fintype β]

def mesh (ι : Type) [Fintype ι] (n : ℕ) := (n : ℝ)⁻¹ • (standardGrid ι : Set (ι → ℝ))

theorem compact_mesh {S : Set (ι → ℝ)} (hc : IsCompact S) {n : ℕ} (hn : 0 < n) :
    (S ∩ mesh ι n).Finite := by
  have he : IsClosedEmbedding (embedZ (ι := ι)) :=
    IsClosedEmbedding.piMap (fun _ : ι => Real.isClosedEmbedding_intCast)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  apply ((he.isCompact_preimage (hc.smul (n : ℝ))).finite_of_discrete.image
    (fun z => (n : ℝ)⁻¹ • embedZ z)).subset
  rintro x ⟨hx,hm⟩
  obtain ⟨z,hz⟩ := (mem_standardGrid _).mp ((Set.mem_inv_smul_set_iff₀ hn' _ _).mp hm)
  refine ⟨z,?_,by simp only [hz,inv_smul_smul₀ hn']⟩
  rw [Set.mem_preimage,hz]
  exact Set.smul_mem_smul_set hx

namespace Frame
variable (F : Frame β ι) [Nontrivial β] (i : β) {n : ℕ}

def shellPts (n : ℕ) :=
  (F.simplex ∩ mesh ι n) \ (interior F.simplex ∩ mesh ι n)

omit [Nontrivial β] in
theorem shell_card (hn : 0 < n) :
    (Nat.card (F.shellPts n) : ℝ) = count F.simplex n - (count (interior F.simplex) n : ℝ) := by
  have hf := compact_mesh F.compact hn
  have hs : interior F.simplex ∩ mesh ι n ⊆ F.simplex ∩ mesh ι n :=
    fun _ h => ⟨interior_subset h.1,h.2⟩
  rw [signed_grid _ hn,signed_grid _ hn,shellPts,Nat.card_coe_set_eq,Nat.card_coe_set_eq,
    Nat.card_coe_set_eq,Set.ncard_sdiff hs (hf.subset hs),Nat.cast_sub (Set.ncard_le_ncard hs hf)]
  rfl

def samples (S : Set (F.tangent i)) (n : ℕ) :=
  S ∩ (n : ℝ)⁻¹ • (F.lattice i : Set (F.tangent i))

theorem pinned_mesh (hn : 0 < n) (x : F.tangent i) :
    F.pinned i x ∈ mesh ι n ↔ x ∈ (n : ℝ)⁻¹ • (F.lattice i : Set (F.tangent i)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [mesh,Set.mem_inv_smul_set_iff₀ hn',Set.mem_inv_smul_set_iff₀ hn',pinned,smul_add]
  have h : (n : ℝ) • embedZ (F.vertices (base i)) ∈ standardGrid ι := by
    rw [Nat.cast_smul_eq_nsmul,← natCast_zsmul]
    exact Submodule.smul_mem _ _ ((mem_standardGrid _).mpr ⟨_,rfl⟩)
  change _ ↔ F.project i ((n : ℝ) • x) ∈ standardGrid ι
  rw [map_smul]
  exact ⟨fun h' => by simpa using (standardGrid ι).sub_mem h' h, fun h' => (standardGrid ι).add_mem h h'⟩

omit [Fintype ι] in
theorem pinned_injective : Function.Injective (F.pinned i) := fun _ _ h =>
  F.project_inj i (add_left_cancel h)

theorem hit_shell (hn : 0 < n) {x : F.tangent i} (h : x ∈ F.samples i (F.facet i) n) :
    F.pinned i x ∈ F.shellPts n := by
  refine ⟨⟨h.1,(F.pinned_mesh i hn _).mpr h.2⟩,?_⟩
  intro hint
  have hh := (F.simplex_dilate_interior one_pos (F.pinned i x)).mp (by rw [one_smul]; exact hint.1) i
  exact hh.ne' (F.pinned_zero i x)

theorem upper (hn : 0 < n) :
    Nat.card (F.shellPts n) ≤ ∑ j, Nat.card (F.samples j (F.facet j) n) := by
  let T := fun j => ↥(F.samples j (F.facet j) n)
  let _ : Finite (F.shellPts n) := (compact_mesh F.compact hn).sdiff.to_subtype
  let _ : ∀ j, Finite (T j) := fun j => Finite.of_injective
    (fun x : T j => (⟨F.pinned j x.val,F.hit_shell j hn x.property⟩ : F.shellPts n))
    (fun _ _ h => Subtype.ext (F.pinned_injective j (congrArg Subtype.val h)))
  let f : (Σ j, T j) → F.shellPts n := fun ⟨j,x⟩ =>
    ⟨F.pinned j x.val,F.hit_shell j hn x.property⟩
  rw [← Nat.card_sigma (β := T)]
  apply Nat.card_le_card_of_surjective f
  rintro ⟨x,⟨hx,hm⟩,hne⟩
  obtain ⟨j,hj⟩ : ∃ j, F.coord (1,x) j = 0 := by
    by_contra! h
    apply hne
    exact ⟨by rw [← one_smul ℝ (interior F.simplex),F.simplex_dilate_interior one_pos]
              exact fun j => lt_of_le_of_ne ((F.simplex_mem x).mp hx j) (Ne.symm (h j)),hm⟩
  obtain ⟨y,hy⟩ := F.pinned_range j x hj
  subst x
  exact ⟨⟨j,⟨y,hx,(F.pinned_mesh j hn _).mp hm⟩⟩,rfl⟩

theorem lower (hn : 0 < n) :
    (∑ j, Nat.card (F.samples j (interior (F.facet j)) n)) ≤ Nat.card (F.shellPts n) := by
  let T := fun j => ↥(F.samples j (interior (F.facet j)) n)
  let _ : Finite (F.shellPts n) := (compact_mesh F.compact hn).sdiff.to_subtype
  let g (j) (x : T j) : F.shellPts n :=
    ⟨F.pinned j x.val,F.hit_shell j hn ⟨interior_subset x.property.1,x.property.2⟩⟩
  let _ : ∀ j, Finite (T j) := fun j => Finite.of_injective (g j)
    (fun _ _ h => Subtype.ext (F.pinned_injective j (congrArg Subtype.val h)))
  rw [← Nat.card_sigma (β := T)]
  apply Nat.card_le_card_of_injective (Sigma.uncurry g)
  rintro ⟨j,x⟩ ⟨k,y⟩ h
  have he : F.pinned j x.val = F.pinned k y.val := congrArg Subtype.val h
  have hj : k = j := by
    by_contra hne
    have hp := F.pinned_pos j x.property.1 hne
    rw [he,F.pinned_zero] at hp
    exact lt_irrefl _ hp
  subst k
  rw [show x = y from Subtype.ext (F.pinned_injective _ he)]

theorem face_limit :
    Tendsto (fun t : ℕ => (Nat.card (F.samples i (F.facet i) t) : ℝ) /
      (t : ℝ)^(Fintype.card ι - 1)) atTop (𝓝 (F.normalizedArea i)) := by
  rw [← F.tangent_rank i]
  exact ZLattice.covolume.tendsto_card_div_pow' (F.lattice i)
    (F.facet_compact i).isBounded (F.facet_compact i).measurableSet
    ((F.facet_convex i).addHaar_frontier volume)

theorem face_open_limit :
    Tendsto (fun t : ℕ => (Nat.card (F.samples i (interior (F.facet i)) t) : ℝ) /
      (t : ℝ)^(Fintype.card ι - 1)) atTop (𝓝 (F.normalizedArea i)) := by
  have h := (F.facet_convex i).addHaar_frontier volume
  rw [← F.tangent_rank i,normalizedArea,Measure.real,← measure_interior_of_null_frontier h]
  exact ZLattice.covolume.tendsto_card_div_pow' (F.lattice i)
    ((F.facet_compact i).isBounded.subset interior_subset) isOpen_interior.measurableSet
    ((F.facet_convex i).interior.addHaar_frontier volume)

theorem boundary_limit :
    Tendsto (fun t : ℕ => ((count F.simplex t : ℝ) - count (interior F.simplex) t) /
      (t : ℝ)^(Fintype.card ι - 1)) atTop (𝓝 (∑ j, F.normalizedArea j)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_finsetSum univ (fun j _ => F.face_open_limit j))
    (tendsto_finsetSum univ (fun j _ => F.face_limit j))
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← sum_div,← F.shell_card ht,← Nat.cast_sum]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (F.lower ht)) (by positivity)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← sum_div,← F.shell_card ht,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (F.upper ht)) (by positivity)

end Frame

end AlgebraicLifting.Ehrhart
