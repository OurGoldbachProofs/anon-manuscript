import AlgebraicLifting.Ehrhart.BMTelescope

/-! Recover a common translation from all projected first moments, then separate points. -/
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

def moment (P : Set (ι → ℝ)) : ι → ℝ :=
  ∫ x in P, x

theorem projected_measure (p : IsCompact P) (q : IsCompact Q)
    {c : ℝ} (hc : ∀ s, mass L P s = mass L Q (s+c)) :
    Measure.map L (volume.restrict P) =
      Measure.map (fun x => L x - c) (volume.restrict Q) := by
  have : IsFiniteMeasure (volume.restrict P) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact p.measure_lt_top⟩
  apply Measure.ext_of_Iic
  intro s
  have hm := L.continuous.measurable
  have hn : Measurable (fun x => L x - c) := hm.sub measurable_const
  rw [Measure.map_apply hm measurableSet_Iic,Measure.map_apply hn measurableSet_Iic,
    Measure.restrict_apply (hm measurableSet_Iic),Measure.restrict_apply (hn measurableSet_Iic),
    inter_comm _ P,inter_comm _ Q]
  have he : Q ∩ (fun x => L x - c) ⁻¹' Iic s = lower L Q (s+c) := by
    ext x
    change (x ∈ Q ∧ L x - c ≤ s) ↔ x ∈ Q ∧ L x ≤ s+c
    rw [sub_le_iff_le_add]
  rw [he]
  change volume (lower L P s) = _
  have H := congrArg ENNReal.ofReal (hc s)
  rwa [mass,mass,Measure.real,Measure.real,
    ENNReal.ofReal_toReal (compact_lower p L s).measure_ne_top,
    ENNReal.ofReal_toReal (compact_lower q L (s+c)).measure_ne_top] at H

theorem projected_moment (p : IsCompact P) (q : IsCompact Q) (hq : volume.real Q = 1)
    {c : ℝ} (hc : ∀ s, mass L P s = mass L Q (s+c)) :
    L (moment Q - moment P) = c := by
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact q.measure_lt_top⟩
  have h : (∫ x in P, L x) = ∫ x in Q, L x - c := by
    have e (μ : Measure (ι → ℝ)) (f : (ι → ℝ) → ℝ) (hf : Continuous f) :
        (∫ y, y ∂Measure.map f μ) = ∫ x, f x ∂μ :=
      integral_map hf.aemeasurable continuous_id.aestronglyMeasurable
    rw [← e _ L L.continuous,projected_measure p q hc]
    exact e _ (fun x => L x - c) (L.continuous.sub continuous_const)
  rw [integral_sub (L.continuous.continuousOn.integrableOn_compact q) (integrable_const c),
    setIntegral_const,hq,one_smul,
    L.integral_comp_comm (φ := fun x => x) (continuous_id.continuousOn.integrableOn_compact p),
    L.integral_comp_comm (φ := fun x => x) (continuous_id.continuousOn.integrableOn_compact q)] at h
  rw [map_sub,moment,moment,h,sub_sub_cancel]

variable [Nonempty ι]

theorem translated_mem (p : IsCompact P) (q : IsCompact Q) (cp : Convex ℝ P) (cq : Convex ℝ Q)
    (hp : volume.real P = 1) (hq : volume.real Q = 1) (hs : radius (P + Q) = 2)
    {x : ι → ℝ} (hx : x ∈ P) : moment Q - moment P + x ∈ Q := by
  by_contra he
  obtain ⟨L,t,hx',ht⟩ := geometric_hahn_banach_point_closed cq q.isClosed he
  have hL : L ≠ 0 := by
    obtain ⟨y,hy⟩ := nonempty (show 0 < volume.real Q by rw [hq]; norm_num)
    intro h
    have e := hx'.trans (ht y hy)
    simp [h] at e
  obtain ⟨c,hc⟩ := mass_translate p q cp cq hL hp hq hs
  rw [map_add,projected_moment p q hq hc] at hx'
  have ht' : L x < t - c := by linarith only [hx']
  have h := mass_pos p cp (by rw [hp]; norm_num) hx ht'
  have hz : lower L Q t = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    exact (ht y hy.1).not_ge hy.2
  rw [hc,sub_add_cancel,mass,hz,measureReal_empty] at h
  exact lt_irrefl _ h

/-- Equality at volume one forces a translation by the difference of barycenters. -/
theorem unit_translation (p : IsCompact P) (q : IsCompact Q) (cp : Convex ℝ P)
    (cq : Convex ℝ Q) (hp : volume.real P = 1) (hq : volume.real Q = 1)
    (hs : radius (P + Q) = 2) : Q = (moment Q - moment P) +ᵥ P := by
  apply Subset.antisymm
  · intro x hx
    rw [mem_vadd_set_iff_neg_vadd_mem,neg_sub,vadd_eq_add]
    rw [add_comm] at hs
    exact translated_mem q p cq cp hq hp hs hx
  rintro _ ⟨x,hx,rfl⟩
  exact translated_mem p q cp cq hp hq hs hx

end Brunn
end AlgebraicLifting.Ehrhart
