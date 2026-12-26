import AlgebraicLifting.Uniqueness.Corner

/-! A cubic error in volume leaves both intermediate coefficients unchanged. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Uniqueness
open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex LogConcave
open scoped Pointwise
namespace Corner

theorem layer {t : ℝ} (ht : 0 < t) :
    cube + t • cube ⊆ (cube + t • cut) ∪ ({1} + t • cube) := by
  rintro _ ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩
  change a + t • b ∈ _
  by_cases h : ∀ i, 1 ≤ a i + t * b i
  · right
    let c := (a + t • b) - 1
    refine Set.mem_add.mpr ⟨1,rfl,c,?_,by dsimp [c]; abel⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
    constructor
    · intro i
      exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (h i))
    intro i
    apply (inv_mul_le_iff₀ ht).mpr
    change a i + t * b i - 1 ≤ t * 1
    linarith only [show a i ≤ 1 from ha.2 i,
      mul_le_mul_of_nonneg_left (show b i ≤ 1 from hb.2 i) ht.le]
  push Not at h
  obtain ⟨i,hi⟩ := h
  left
  let x := Function.update a i (a i + t * b i)
  let y := Function.update b i 0
  have hx : x ∈ cube := by
    constructor <;> intro j <;> by_cases hj : j = i
    · rw [hj,show x i = _ from Function.update_self ..]
      exact add_nonneg (ha.1 i) (mul_nonneg ht.le (hb.1 i))
    · rw [show x j = _ from Function.update_of_ne hj ..]
      exact ha.1 j
    · rw [hj,show x i = _ from Function.update_self ..]
      exact hi.le
    rw [show x j = _ from Function.update_of_ne hj ..]
    exact ha.2 j
  have hy : y ∈ cut := by
    apply wall_mem _ (i := i) (Function.update_self ..)
    exact ⟨fun j => by by_cases hj : j = i <;> simp [hj]; exact hb.1 j,
      fun j => by by_cases hj : j = i <;> simp [hj]; exact hb.2 j⟩
  refine Set.mem_add.mpr ⟨x,hx,_,Set.mem_smul_set.mpr ⟨y,hy,rfl⟩,?_⟩
  funext j
  by_cases hj : j = i <;> simp [x,y,hj]

theorem squeeze {t : ℝ} (ht : 0 < t) :
    (1+t)^3 - t^3 ≤ volume.real (cube + t • cut) ∧ volume.real (cube + t • cut) ≤ (1+t)^3 := by
  have hc := cube_poly.body
  have hq := cut_poly.body
  have he : volume.real (cube + t • cube) = (1+t)^3 := by
    have h := hc.convex.add_smul (show (0:ℝ) ≤ 1 by norm_num) ht.le
    rw [one_smul] at h
    rw [← h,volume_dilate _ (by positivity : 0 ≤ 1+t),Fintype.card_fin,cube_volume,mul_one]
  rw [← he]
  constructor
  · have hf := (hc.add (hq.smul t)).compact.union
      (isCompact_singleton (x := (1 : Fin 3 → ℝ)) |>.add (hc.smul t).compact)
    have h := (measureReal_mono (μ := volume) (layer ht) hf.measure_ne_top).trans
      (measureReal_union_le _ _)
    rw [translate_volume,volume_dilate _ ht.le,cube_volume,Fintype.card_fin,mul_one] at h
    exact sub_le_iff_le_add.mpr h
  apply measureReal_mono _ (hc.add (hc.smul t)).compact.measure_ne_top
  exact Set.add_subset_add Set.Subset.rfl (Set.image_mono cut_le)

theorem coefficients : term cube cut 1 = 1 ∧ term cube cut 2 = 1 := by
  let a := term cube cut 1
  let b := term cube cut 2
  let c := term cube cut 3
  have he (t : ℝ) (ht : 0 < t) :
      0 ≤ 3*(a-1)+t*(3*(b-1)+t*c) ∧ 3*(a-1)+t*(3*(b-1)+t*c) ≤ t^2 := by
    obtain ⟨hl,hu⟩ := squeeze ht
    rw [volume_expansion cube_poly.body cut_poly.body ht.le] at hl hu
    norm_num [Fintype.card_fin,sum_range_succ,Nat.choose,term_zero cube_poly.body,cube_volume] at hl hu
    dsimp only [a,b,c]
    constructor
    · apply nonneg_of_mul_nonneg_right _ ht
      linarith only [hl]
    apply le_of_mul_le_mul_left _ ht
    linarith only [hu]
  have limit (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (hg0 : g 0 = 0)
      (h : ∀ t : ℝ, 0 < t → 0 ≤ f t ∧ f t ≤ g t) : f 0 = 0 := by
    have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ f t ∧ f t ≤ g t :=
      by filter_upwards [self_mem_nhdsWithin] with t ht; exact h t ht
    exact le_antisymm ((le_of_tendsto_of_tendsto hf.continuousWithinAt hg.continuousWithinAt
      (hh.mono fun _ h' => h'.2)).trans_eq hg0)
      (ge_of_tendsto hf.continuousWithinAt (hh.mono fun _ h' => h'.1))
  have h₁ := limit (fun t => 3*(a-1)+t*(3*(b-1)+t*c)) (fun t => t^2)
    (by fun_prop) (by fun_prop) (by norm_num) he
  have ha : a = 1 := by linarith only [h₁]
  have h₂ := limit (fun t => 3*(b-1)+t*c) id (by fun_prop) continuous_id rfl (by
    intro t ht
    have h := he t ht
    rw [ha,sub_self,mul_zero,zero_add,pow_two] at h
    exact ⟨nonneg_of_mul_nonneg_right h.1 ht,le_of_mul_le_mul_left h.2 ht⟩)
  exact ⟨ha,show b = 1 by linarith only [h₂]⟩

end Corner
open Corner

theorem af_cap_body_counterexample :
    FinitePoly cut ∧ FinitePoly cube ∧ 0 < volume.real cut ∧ 0 < volume.real cube ∧
    (¬ ∃ s : ℝ, 0 < s ∧ ∃ v, cut = s • cube + {v}) ∧
    mixedVolume ![cut,cube,cube] ^ 2 =
      mixedVolume ![cut,cut,cube] * mixedVolume ![cube,cube,cube] := by
  refine ⟨cut_poly,cube_poly,cut_positive,by rw [cube_volume]; norm_num,not_copy,?_⟩
  rw [← form_three,← form_three,← form_three,form_diag _ _ cube_poly.body,form_one,
    form_two (by decide : (0 : Fin 3) ≠ 1),cube_volume]
  obtain ⟨h₁,h₂⟩ := coefficients
  norm_num [term,Nat.factorial] at h₁ h₂ ⊢
  have he : mixedCoeff cube cut 1 = 6 := by linarith
  rw [he]
  linarith

end AlgebraicLifting.Uniqueness
