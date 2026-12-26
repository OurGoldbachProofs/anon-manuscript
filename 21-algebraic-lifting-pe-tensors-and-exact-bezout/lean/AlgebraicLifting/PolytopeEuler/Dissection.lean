import AlgebraicLifting.LogConcave.FanSimple
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Euler weights of relatively open convex cones. We prove finite additivity
by cutting along a list of hyperplanes. The cuts need not be transverse. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.PolytopeEuler

open Module Finset Filter Topology

variable {E : Type} [AddCommGroup E] [Module ℝ E]

structure Cell (S : Set E) (W : Submodule ℝ E) : Prop where
  subset : S ⊆ W
  convex : Convex ℝ S
  move : ∀ x ∈ S, ∀ y ∈ W, ∀ᶠ t : ℝ in 𝓝 0, x + t • y ∈ S

variable {S T : Set E} {W U : Submodule ℝ E}

theorem Cell.whole (W : Submodule ℝ E) : Cell (W : Set E) W :=
  ⟨Set.Subset.rfl,W.convex,fun _ hx _ hy =>
    Eventually.of_forall fun t => W.add_mem hx (W.smul_mem t hy)⟩

theorem Cell.inter (h : Cell S W) (g : Cell T U) : Cell (S ∩ T) (W ⊓ U) :=
  ⟨fun _ hx => ⟨h.subset hx.1,g.subset hx.2⟩,h.convex.inter g.convex,
    fun x hx y hy => (h.move x hx.1 y hy.1).and (g.move x hx.2 y hy.2)⟩

theorem Cell.slice {ι : Type} [Finite ι] (h : Cell S W) (L : ι → Dual ℝ E) :
    Cell (S ∩ ⋂ i, {x | L i x < 0}) W := by
  refine ⟨fun _ hx => h.subset hx.1,h.convex.inter (convex_iInter fun i =>
    convex_halfSpace_lt (L i).isLinear _),fun x hx y hy => (h.move x hx.1 y hy).and ?_⟩
  simp only [Set.mem_iInter,Set.mem_ofPred_eq,map_add,map_smul,smul_eq_mul,eventually_all]
  intro i
  have h₀ : L i x < 0 := Set.mem_iInter.mp hx.2 i
  have hf : Continuous (fun t : ℝ => L i x + t * L i y) := by fun_prop
  exact hf.continuousAt.eventually_lt continuousAt_const (by simpa using h₀)

theorem Cell.cut_lt (h : Cell S W) (f : Dual ℝ E) : Cell (S ∩ {x | f x < 0}) W := by
  simpa only [Set.iInter_const] using h.slice (fun _ : Unit => f)

theorem Cell.cut_gt (h : Cell S W) (f : Dual ℝ E) : Cell (S ∩ {x | 0 < f x}) W := by
  simpa using h.cut_lt (-f)

theorem Cell.linear (h : Cell S W) (hs : S.Nonempty) : Submodule.span ℝ S = W := by
  refine le_antisymm (Submodule.span_le.mpr h.subset) ?_
  obtain ⟨x,hx⟩ := hs
  intro y hy
  obtain ⟨t,ht,hx'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((h.move x hx y hy).filter_mono nhdsWithin_le_nhds)).exists
  have h₁ := (Submodule.span ℝ S).sub_mem (Submodule.subset_span hx') (Submodule.subset_span hx)
  simpa only [add_sub_cancel_left,inv_smul_smul₀ ht.ne'] using
    (Submodule.span ℝ S).smul_mem t⁻¹ h₁

open scoped Classical in
def weight (S : Set E) : ℤ :=
  if S.Nonempty then (-1 : ℤ) ^ finrank ℝ (Submodule.span ℝ S) else 0

@[simp] theorem weight_empty : weight (∅ : Set E) = 0 := by simp [weight]

theorem Cell.weight_eq (h : Cell S W) (hs : S.Nonempty) :
    weight S = (-1 : ℤ) ^ finrank ℝ W := by rw [weight,ite_eq_left hs,h.linear hs]

variable [FiniteDimensional ℝ E]

theorem rank_cut (f : Dual ℝ E) (h : ∃ x ∈ W, f x ≠ 0) :
    finrank ℝ (W ⊓ LinearMap.ker f : Submodule ℝ E) + 1 = finrank ℝ W := by
  have hn : f.domRestrict W ≠ 0 := by
    obtain ⟨x,hx,hne⟩ := h
    exact fun he => hne (DFunLike.congr_fun he ⟨x,hx⟩)
  rw [← Submodule.map_comap_subtype,Submodule.finrank_map_subtype_eq,← LinearMap.ker_domRestrict]
  exact Dual.finrank_ker_add_one_of_ne_zero hn

omit [FiniteDimensional ℝ E] in
theorem Cell.two_sides (h : Cell S W) {f : Dual ℝ E} {x : E} (hx : x ∈ S)
    (h₀ : f x = 0) (hn : ∃ y ∈ W, f y ≠ 0) :
    (S ∩ {y | f y < 0}).Nonempty ∧ (S ∩ {y | 0 < f y}).Nonempty := by
  obtain ⟨y,hy,hne⟩ := hn
  obtain ⟨t,ht,hp,hm⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (((h.move x hx y hy).and (h.move x hx (-y) (W.neg_mem hy))).filter_mono
      nhdsWithin_le_nhds)).exists
  have he : f (x + t • y) = t * f y := by rw [map_add,map_smul,smul_eq_mul,h₀,zero_add]
  have he' : f (x + t • -y) = -(t * f y) := by
    rw [map_add,map_smul,smul_eq_mul,h₀,zero_add,map_neg,mul_neg]
  rcases lt_or_gt_of_ne hne with h' | h'
  · have hn' := mul_neg_of_pos_of_neg ht h'
    exact ⟨⟨_,hp,he.trans_lt hn'⟩,⟨_,hm,(neg_pos.mpr hn').trans_eq he'.symm⟩⟩
  have hp' := mul_pos ht h'
  exact ⟨⟨_,hm,he'.trans_lt (neg_neg_of_pos hp')⟩,⟨_,hp,hp'.trans_eq he.symm⟩⟩

theorem Cell.cut (h : Cell S W) (f : Dual ℝ E) :
    weight S = weight (S ∩ {x | f x < 0}) + weight (S ∩ (LinearMap.ker f : Set E)) +
      weight (S ∩ {x | 0 < f x}) := by
  by_cases hz : (S ∩ (LinearMap.ker f : Set E)).Nonempty
  · obtain ⟨x,hx,he⟩ := hz
    by_cases hn : ∃ y ∈ W, f y ≠ 0
    · obtain ⟨hl,hr⟩ := h.two_sides hx (LinearMap.mem_ker.mp he) hn
      rw [h.weight_eq ⟨_,hx⟩,(h.cut_lt f).weight_eq hl,(h.cut_gt f).weight_eq hr,
        (h.inter (Cell.whole _)).weight_eq ⟨x,hx,he⟩,← rank_cut f hn,pow_succ]
      ring
    push Not at hn
    have hz : S ⊆ (LinearMap.ker f : Set E) := fun _ hy => hn _ (h.subset hy)
    have h₁ : S ∩ {y | f y < 0} = ∅ := Set.eq_empty_of_forall_notMem
      fun _ hy => (hn _ (h.subset hy.1)).not_lt hy.2
    have h₂ : S ∩ {y | 0 < f y} = ∅ := Set.eq_empty_of_forall_notMem
      fun _ hy => (hn _ (h.subset hy.1)).not_gt hy.2
    simp [Set.inter_eq_self_of_subset_left hz,h₁,h₂]
  have hn (x) (hx : x ∈ S) : f x ≠ 0 := fun he => hz ⟨x,hx,he⟩
  have hz' : S ∩ (LinearMap.ker f : Set E) = ∅ := Set.not_nonempty_iff_eq_empty.mp hz
  by_cases hl : (S ∩ {x | f x < 0}).Nonempty
  · obtain ⟨x,hx,hlt⟩ := hl
    have hs : S ⊆ {x | f x < 0} := by
      intro y hy
      by_contra he
      have h₀ : f x < 0 := hlt
      have h₁ : 0 ≤ f y := le_of_not_gt he
      have hp : 0 < f y - f x := by linarith
      have hm := h.convex hx hy (div_nonneg h₁ hp.le) (div_nonneg (neg_nonneg.mpr h₀.le) hp.le)
        (by rw [← add_div,← sub_eq_add_neg,div_self hp.ne'])
      apply hn _ hm
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      ring
    have hr : S ∩ {y | 0 < f y} = ∅ := Set.eq_empty_of_forall_notMem
      fun _ hy => (show f _ < 0 from hs hy.1).not_gt hy.2
    rw [Set.inter_eq_self_of_subset_left hs,hr,hz',weight_empty,add_zero,add_zero]
  have hr : S ⊆ {x | 0 < f x} := fun x hx =>
    (hn x hx).symm.lt_of_le (le_of_not_gt fun hlt => hl ⟨x,hx,hlt⟩)
  rw [Set.inter_eq_self_of_subset_left hr,Set.not_nonempty_iff_eq_empty.mp hl,hz',weight_empty,
    add_zero,zero_add]


/-- A family of relatively open convex cells is additive whenever it
partitions the ambient cell and membership is decided by finitely many signs. -/
theorem dissection {ι : Type} (s : Finset ι) (P : ι → Set E)
    (hc : ∀ i ∈ s, ∃ A, Cell (P i) A)
    (h : Cell S W) (cover : ∀ x ∈ S, ∃! i, i ∈ s ∧ x ∈ P i)
    (L : Finset (Dual ℝ E))
    (signs : ∀ x ∈ S, ∀ y ∈ S, (∀ f ∈ L, f x ≤ 0 ↔ f y ≤ 0) →
      ∀ i ∈ s, x ∈ P i → y ∈ P i) :
    weight S = ∑ i ∈ s, weight (S ∩ P i) := by
  classical
  induction L using Finset.induction_on generalizing S W with
  | empty =>
    rcases S.eq_empty_or_nonempty with he|⟨x,hx⟩
    · simp [he]
    obtain ⟨i,⟨hi,hi'⟩,hu⟩ := cover x hx
    rw [sum_eq_single_of_mem i hi]
    · have hs : S ⊆ P i := fun y hy => signs _ hx _ hy (by simp) _ hi hi'
      rw [Set.inter_eq_self_of_subset_left hs]
    intro j hj hne
    have he : S ∩ P j = ∅ := Set.eq_empty_of_forall_notMem
      fun _ hy => hne (hu j ⟨hj,signs _ hy.1 _ hx (by simp) _ hj hy.2⟩)
    rw [he,weight_empty]
  | insert f L _ ih =>
    have step {V : Submodule ℝ E} {T : Set E} (ht : Cell (S ∩ T) V)
        (same : ∀ x ∈ T, ∀ y ∈ T, f x ≤ 0 ↔ f y ≤ 0) :
        weight (S ∩ T) = ∑ i ∈ s, weight (S ∩ T ∩ P i) := by
      refine ih ht (fun x hx => cover x hx.1) (fun x hx y hy hl => signs x hx.1 y hy.1 ?_)
      intro g hg
      rcases mem_insert.mp hg with rfl|hg
      · exact same _ hx.2 _ hy.2
      exact hl g hg
    rw [h.cut f,step (h.cut_lt f) (fun _ hx _ hy => iff_of_true (le_of_lt hx) (le_of_lt hy)),
      step (h.inter (Cell.whole (LinearMap.ker f))) (fun _ hx _ hy =>
        iff_of_true (le_of_eq hx) (le_of_eq hy)),
      step (h.cut_gt f) (fun _ hx _ hy => iff_of_false (not_le.mpr hx) (not_le.mpr hy)),
      ← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨_,ha⟩ := hc _ hi
    rw [(h.inter ha).cut f]
    rw [Set.inter_right_comm S (P i),Set.inter_right_comm S (P i),Set.inter_right_comm S (P i)]


end AlgebraicLifting.PolytopeEuler

