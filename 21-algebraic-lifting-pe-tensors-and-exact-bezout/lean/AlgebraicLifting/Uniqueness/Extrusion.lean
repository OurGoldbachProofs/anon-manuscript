import AlgebraicLifting.Uniqueness.Span

/-! A finite cover by equal shorter extrusions gives a lower bound for
the first variation even at a set of zero volume. -/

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

theorem interval {t : ℝ} (ht : 0 < t) (v : V n) :
    t • segment ℝ 0 v = (fun s : ℝ => s • v) '' Set.Icc 0 t := by
  rw [segment_eq_image,show ∀ A : Set (V n), t • A = (fun z => t • z) '' A from fun _ => rfl,
      Set.image_image]
  ext x
  constructor
  · rintro ⟨a,⟨ha,hb⟩,rfl⟩
    exact ⟨t*a,⟨mul_nonneg ht.le ha,mul_le_of_le_one_right ht.le hb⟩,
      by simp [smul_smul]⟩
  rintro ⟨s,⟨hs,hst⟩,rfl⟩
  exact ⟨s/t,⟨div_nonneg hs ht.le,(div_le_one ht).mpr hst⟩,
    by simp [smul_smul,mul_div_cancel₀ _ ht.ne']⟩

theorem cover (v : V n) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    P + (r+t) • segment ℝ 0 v ⊆
    P + r • segment ℝ 0 v ∪ ({r • v} + (P + t • segment ℝ 0 v)) := by
  rw [interval (add_pos hr ht),interval hr,interval ht]
  rintro _ ⟨x,hx,_,⟨s,⟨hs,hs'⟩,rfl⟩,rfl⟩
  rcases le_or_gt s r with h|h
  · exact Or.inl (Set.add_mem_add hx ⟨s,⟨hs,h⟩,rfl⟩)
  right
  refine Set.mem_add.mpr ⟨_,rfl,_,Set.add_mem_add hx
    (Set.mem_image_of_mem (fun a : ℝ => a • v) (show s-r ∈ Set.Icc 0 t from
      ⟨(sub_pos.mpr h).le,sub_le_iff_le_add'.mpr hs'⟩)),?_⟩
  change r • v + (x + (s-r) • v) = x + s • v
  rw [add_left_comm,← add_smul,add_sub_cancel]

theorem budget (p : Body P) (v : V n) {t : ℝ} (ht : 0 < t) (m : ℕ) (hm : 0 < m) :
    volume.real (P + ((m:ℝ)*t) • segment ℝ 0 v) ≤
      (m:ℝ) * volume.real (P + t • segment ℝ 0 v) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · simp [hz]
    have hm' := Nat.pos_of_ne_zero hz
    have hr : 0 < (m:ℝ)*t := by positivity
    have hq (a : ℝ) := (p.add ((Body.segment v).smul a)).compact
    have hc := (hq (m*t)).union
      ((isCompact_singleton (x := (m:ℝ) • (t • v))).add (hq t))
    rw [smul_smul] at hc
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul]
    refine (measureReal_mono (cover v hr ht) hc.measure_ne_top).trans
      ((measureReal_union_le _ _).trans ?_)
    rw [translate_volume]
    exact add_le_add (ih hm') le_rfl

theorem segment_le (p : Body P) (hz : volume.real P = 0) (v : V n) :
    volume.real (P + segment ℝ 0 v) ≤ variation P (segment ℝ 0 v) := by
  have ht : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  apply ge_of_tendsto ((first_variation p (Body.segment v)).comp ht)
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hp : (0 : ℝ) < m := by positivity
  have h := budget p v (inv_pos.mpr hp) m hm
  rw [mul_inv_cancel₀ hp.ne',one_smul] at h
  simp only [Function.comp_apply,hz,sub_zero,div_inv_eq_mul]
  exact h.trans_eq (mul_comm _ _)

theorem zero_variation (p : Body P) (hz : volume.real P = 0)
    (h : ∀ v : V n, volume.real (P + segment ℝ 0 v) = 0) (v : V n) :
    variation P (segment ℝ 0 v) = 0 := by
  apply tendsto_nhds_unique (first_variation p (Body.segment v))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he : t • segment ℝ 0 v = segment ℝ 0 (t • v) := by
    rw [segment_eq_image,segment_eq_image,show ∀ A : Set (V n), t • A = (fun z => t • z) '' A from fun _ => rfl,
      Set.image_image]
    simp only [smul_zero,zero_add,smul_smul,mul_comm t]
  rw [he,h,hz,sub_zero,zero_div]

end Flat
end AlgebraicLifting.Uniqueness
