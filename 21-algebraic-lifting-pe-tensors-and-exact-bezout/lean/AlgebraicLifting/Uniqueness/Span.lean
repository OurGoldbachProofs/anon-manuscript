import AlgebraicLifting.Uniqueness.UnitNormals
import AlgebraicLifting.LogConcave.FanArea
import AlgebraicLifting.Convex.Zonotope

/-! A compact convex set has codimension at least two precisely when
extrusion in every single direction still has zero volume. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Uniqueness
open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex LogConcave
open scoped Pointwise
namespace Flat
open Fan Module
variable {n : ℕ} {P Q : Set (V n)}

theorem volume_iff_span (p : Body P) :
    volume.real P = 0 ↔ vectorSpan ℝ P ≠ ⊤ := by
  rw [ne_eq,← AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty _ _ _ p.ne]
  constructor
  · intro hv h
    have h' := p.convex.interior_nonempty_iff_affineSpan_eq_top.mpr h
    exact (ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume h').ne'
      p.compact.measure_ne_top).ne' hv
  intro h
  rw [Measure.real,measure_mono_null (subset_affineSpan ℝ P)
    (Measure.addHaar_affineSubspace volume _ h),ENNReal.toReal_zero]

theorem span_extrusion (p : Body P) (v : V n) :
    vectorSpan ℝ (P + segment ℝ 0 v) = vectorSpan ℝ P ⊔ Submodule.span ℝ {v} := by
  have hs : P ⊆ P + segment ℝ 0 v := by
    intro x hx
    exact Set.mem_add.mpr ⟨x,hx,0,left_mem_segment ℝ 0 v,add_zero _⟩
  refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (vectorSpan_mono _ hs) ?_)
  · rintro _ ⟨_,⟨x,hx,u,hu,rfl⟩,_,⟨y,hy,w,hw,rfl⟩,rfl⟩
    have h {z : V n} (hz : z ∈ segment ℝ 0 v) : z ∈ Submodule.span ℝ {v} := by
      rw [segment_eq_image] at hz
      obtain ⟨t,_,rfl⟩ := hz
      simp only [smul_zero,zero_add]
      exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton v))
    change (x + u) - (y + w) ∈ _
    rw [add_sub_add_comm]
    exact Submodule.add_mem_sup (vsub_mem_vectorSpan ℝ hx hy)
      (Submodule.sub_mem _ (h hu) (h hw))
  rw [Submodule.span_singleton_le_iff_mem]
  obtain ⟨x,hx⟩ := p.ne
  have h := vsub_mem_vectorSpan ℝ (Set.add_mem_add hx (right_mem_segment ℝ 0 v)) (hs hx)
  simpa using h

theorem flat_iff (p : Body P) (hz : volume.real P = 0) :
    finrank ℝ (vectorSpan ℝ P) < n ↔ ∀ v : V n, volume.real (P + segment ℝ 0 v) = 0 := by
  have hd : finrank ℝ (V n) = n+1 := by rw [finrank_pi,Fintype.card_fin]
  have hu := (volume_iff_span p).mp hz
  constructor
  · intro h v
    rw [volume_iff_span (p.add (Body.segment v)),span_extrusion p]
    by_cases hv : v ∈ vectorSpan ℝ P
    · rwa [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)]
    intro ht
    have he := Submodule.finrank_sup_span_singleton hv
    rw [ht,finrank_top,hd] at he
    exact h.ne (Nat.succ.inj he.symm)
  intro h
  obtain ⟨v,hv⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hu)
  have ht := h v
  rw [volume_iff_span (p.add (Body.segment v)),span_extrusion p] at ht
  have he := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
  rw [Submodule.finrank_sup_span_singleton hv.2,finrank_top,hd] at he
  exact Nat.lt_of_succ_lt_succ he

end Flat
end AlgebraicLifting.Uniqueness
