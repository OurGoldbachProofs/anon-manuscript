import AlgebraicLifting.Convex.BrunnMinkowski

/-! Distribution of a nonzero linear functional on a compact set. -/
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

def lower (L : (ι → ℝ) →L[ℝ] ℝ) (P : Set (ι → ℝ)) (r : ℝ) :=
  P ∩ {x | L x ≤ r}

def upper (L : (ι → ℝ) →L[ℝ] ℝ) (P : Set (ι → ℝ)) (r : ℝ) :=
  P ∩ {x | r ≤ L x}

def mass (L : (ι → ℝ) →L[ℝ] ℝ) (P : Set (ι → ℝ)) (r : ℝ) :=
  volume.real (lower L P r)

omit [Fintype ι] in
theorem compact_lower (p : IsCompact P) (L : (ι → ℝ) →L[ℝ] ℝ) (r : ℝ) :
    IsCompact (lower L P r) :=
  p.inter_right (isClosed_le L.continuous continuous_const)

omit [Fintype ι] in
theorem compact_upper (p : IsCompact P) (L : (ι → ℝ) →L[ℝ] ℝ) (r : ℝ) :
    IsCompact (upper L P r) :=
  p.inter_right (isClosed_le continuous_const L.continuous)

theorem hyperplane_null (hL : L ≠ 0) (r : ℝ) :
    volume {x : ι → ℝ | L x = r} = 0 := by
  rcases Set.eq_empty_or_nonempty {x : ι → ℝ | L x = r} with he|⟨z,hz⟩
  · rw [he,measure_empty]
  change L z = r at hz
  have hk : LinearMap.ker L.toLinearMap ≠ ⊤ :=
    fun h => hL (ContinuousLinearMap.ext fun x =>
      DFunLike.congr_fun (LinearMap.ker_eq_top.mp h) x)
  apply measure_mono_null _ ((measure_preimage_add_right volume (-z) _).trans
    (Measure.addHaar_submodule volume _ hk))
  intro x hx
  change L x = r at hx
  change L (x + -z) = 0
  rw [map_add,map_neg,hz,hx,add_neg_cancel]

theorem split (p : IsCompact P) (hL : L ≠ 0) (r : ℝ) :
    mass L P r + volume.real (upper L P r) = volume.real P := by
  have hu : lower L P r ∪ upper L P r = P := by
    ext x
    simp only [lower,upper,mem_union,mem_inter_iff,mem_ofPred_eq,← and_or_left,le_total,and_true]
  unfold mass
  rw [← measureReal_union₀ (compact_upper p L r).measurableSet.nullMeasurableSet _
    (compact_lower p L r).measure_ne_top (compact_upper p L r).measure_ne_top,hu]
  exact measure_mono_null (fun x hx => le_antisymm hx.1.2 hx.2.2) (hyperplane_null hL r)

theorem mass_mono (p : IsCompact P) (L : (ι → ℝ) →L[ℝ] ℝ) :
    Monotone (mass L P) :=
  fun _ y h => measureReal_mono (inter_subset_inter_right P (fun _ hx => le_trans hx h))
    (compact_lower p L y).measure_ne_top

theorem mass_le (p : IsCompact P) (L : (ι → ℝ) →L[ℝ] ℝ) (r : ℝ) :
    mass L P r ≤ volume.real P :=
  measureReal_mono inter_subset_left p.measure_ne_top

theorem mass_continuous (p : IsCompact P) (hL : L ≠ 0) :
    Continuous (mass L P) := by
  let μ := (volume : Measure (ι → ℝ)).restrict P
  have : IsFiniteMeasure μ := ⟨by
    rw [show μ = volume.restrict P from rfl,Measure.restrict_apply_univ]
    exact p.measure_lt_top⟩
  let F := fun r : ℝ => ({x | L x ≤ r} : Set (ι → ℝ)).indicator (1 : (ι → ℝ) → ℝ)
  have hm (r : ℝ) : MeasurableSet {x | L x ≤ r} :=
    (isClosed_le L.continuous continuous_const).measurableSet
  have he : mass L P = fun r => ∫ x, F r x ∂μ := by
    funext r
    rw [show F r = _ from rfl,integral_indicator_one (hm r),Measure.real,
      show μ = volume.restrict P from rfl,Measure.restrict_apply (hm r),inter_comm]
    rfl
  rw [he,continuous_iff_continuousAt]
  intro r
  refine continuousAt_of_dominated
    (Eventually.of_forall fun t => aestronglyMeasurable_const.indicator (hm t))
    (bound := fun _ => (1:ℝ)) ?_ (integrable_const _) ?_
  · refine Eventually.of_forall fun t => Eventually.of_forall fun x => ?_
    by_cases h : L x ≤ t <;> simp [F,h]
  have ha : ∀ᵐ x ∂μ, L x ≠ r := ae_restrict_of_ae (by
    rw [ae_iff]
    simpa only [not_not] using hyperplane_null hL r)
  filter_upwards [ha] with x hx
  rcases hx.lt_or_gt with h|h
  · apply (continuousAt_const (y := (1:ℝ))).congr
    filter_upwards [lt_mem_nhds h] with y hy
    simp [F,le_of_lt hy]
  apply (continuousAt_const (y := (0:ℝ))).congr
  filter_upwards [gt_mem_nhds h] with y hy
  simp [F,not_le.mpr hy]

theorem mass_exists (p : IsCompact P) (hL : L ≠ 0) {m : ℝ}
    (hm : 0 ≤ m) (hm' : m ≤ volume.real P) : ∃ r, mass L P r = m := by
  obtain ⟨a,ha⟩ := (p.image L.continuous).bddBelow
  obtain ⟨b,hb⟩ := (p.image L.continuous).bddAbove
  have e₁ : lower L P (a-1) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact (not_le.mpr (sub_one_lt a)) (le_trans (ha (mem_image_of_mem _ hx.1)) hx.2)
  have e₂ : lower L P b = P := inter_eq_self_of_subset_left
    (fun _ hx => hb (mem_image_of_mem _ hx))
  exact intermediate_value_univ (a-1) b (mass_continuous p hL)
    (show m ∈ Icc _ _ from ⟨by simpa [mass,e₁] using hm,by simpa [mass,e₂] using hm'⟩)

end Brunn
end AlgebraicLifting.Ehrhart
