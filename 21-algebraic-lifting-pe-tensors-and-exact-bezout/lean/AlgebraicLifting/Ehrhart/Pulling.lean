import Mathlib

/-! Lexicographic minimization selects a coherent simplicial subdivision.
An exchange is tested only against the zero coordinates of a candidate. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Ehrhart
open Finset Filter Topology
open scoped Pointwise

variable {α : Type} [LinearOrder α]

/-- A vector decreasing the first coordinate which it changes. -/
def descent (d : α → ℝ) := ∃ i, d i < 0 ∧ ∀ j < i, d j = 0

theorem descent_or_neg [Fintype α] {d : α → ℝ} (h : d ≠ 0) : descent d ∨ descent (-d) := by
  let s := univ.filter fun i => d i ≠ 0
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hn : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let a := s.min' hn
  have ha : d a ≠ 0 := (mem_filter.mp (s.min'_mem hn)).2
  have hz (j : α) (hj : j < a) : d j = 0 := by
    by_contra he
    exact (not_le_of_gt hj) (s.min'_le j (mem_filter.mpr ⟨mem_univ _,he⟩))
  rcases ha.lt_or_gt with hlt | hgt
  · exact .inl ⟨a,hlt,hz⟩
  exact .inr ⟨a,neg_lt_zero.mpr hgt,fun j hj => by simp [hz j hj]⟩

theorem minimize_coords (S : Set (α → ℝ)) (hc : IsCompact S) (hn : S.Nonempty)
    (s : Finset α) :
    ∃ T : Set (α → ℝ), IsCompact T ∧ T.Nonempty ∧ T ⊆ S ∧
      (∀ x ∈ T, ∀ y ∈ S, ∀ i ∈ s, (∀ j < i, y j = x j) → x i ≤ y i) ∧
      ∀ x ∈ T, ∀ y ∈ S, (∀ i ∈ s, y i = x i) → y ∈ T := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨S,hc,hn,Set.Subset.rfl,by simp,fun _ _ _ hy _ => hy⟩
    let a := s.max' hs
    have ha : a ∈ s := s.max'_mem hs
    obtain ⟨T,ht,htn,hsub,hmin,hsat⟩ := ih _ (erase_ssubset ha)
    obtain ⟨z,hz,hzmin⟩ := ht.exists_isMinOn htn (continuous_apply a).continuousOn
    refine ⟨T ∩ {x | x a = z a},ht.inter_right (isClosed_eq (continuous_apply a) continuous_const),
      ⟨z,hz,rfl⟩,Set.inter_subset_left.trans hsub,?_,?_⟩
    · intro x hx y hy i hi hpre
      by_cases h : i = a
      · subst i
        rw [show x a = z a from hx.2]
        apply hzmin
        apply hsat x hx.1 y hy
        intro j hj
        exact hpre j (lt_of_le_of_ne (s.le_max' j (mem_erase.mp hj).2) (mem_erase.mp hj).1)
      exact hmin x hx.1 y hy i (mem_erase.mpr ⟨h,hi⟩) hpre
    intro x hx y hy he
    exact ⟨hsat x hx.1 y hy (fun i hi => he i (mem_erase.mp hi).2),(he a ha).trans hx.2⟩

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Support test for lexicographically minimal lifts in a nonnegative cone. -/
def admissible (A : (α → ℝ) →ₗ[ℝ] E) (s : Finset α) : Prop :=
  ∀ d : α → ℝ, A d = 0 → (∀ i, i ∉ s → 0 ≤ d i) → ¬ descent d

def extend (s : Finset α) : (s → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun z i := if hi : i ∈ s then z ⟨i,hi⟩ else 0
  map_add' z w := by ext i; by_cases h : i ∈ s <;> simp [h]
  map_smul' t z := by ext i; by_cases h : i ∈ s <;> simp [h]

theorem extend_apply (s : Finset α) (z : s → ℝ) (i : s) : extend s z i = z i := by
  simp [extend,i.property]

theorem extend_zero (s : Finset α) (z : s → ℝ) (i : α) (h : i ∉ s) :
    extend s z i = 0 := by simp [extend,h]

theorem extend_pos_iff (s : Finset α) {z : s → ℝ} (hz : ∀ i, 0 < z i) (i : α) :
    0 < extend s z i ↔ i ∈ s := by
  by_cases h : i ∈ s
  · simpa only [h,iff_true] using (show 0 < extend s z i by
      rw [show i = (⟨i,h⟩ : s).val by rfl]
      rw [extend_apply]
      exact hz _)
  simp [extend_zero _ _ _ h,h]

theorem extend_nonneg (s : Finset α) {z : s → ℝ} (hz : 0 ≤ z) : 0 ≤ extend s z := by
  intro i
  by_cases h : i ∈ s
  · exact (extend_apply s z ⟨i,h⟩).symm ▸ hz ⟨i,h⟩
  exact le_of_eq (extend_zero _ _ _ h).symm

variable {A : (α → ℝ) →ₗ[ℝ] E} {s t : Finset α}

variable [Fintype α]

theorem admissible.unique (hs : admissible A s) (ht : admissible A t)
    {z : s → ℝ} {u : t → ℝ} (hz : 0 ≤ z) (hu : 0 ≤ u)
    (he : A (extend s z) = A (extend t u)) : extend s z = extend t u := by
  by_contra h
  rcases descent_or_neg (sub_ne_zero.mpr h) with h'|h'
  · apply ht _ (by rw [map_sub,he,sub_self]) _ h'
    intro i hi
    rw [Pi.sub_apply,extend_zero _ _ _ hi,sub_zero]
    exact extend_nonneg _ hz i
  rw [neg_sub] at h'
  apply hs _ (by rw [map_sub,he,sub_self]) _ h'
  intro i hi
  rw [Pi.sub_apply,extend_zero _ _ _ hi,sub_zero]
  exact extend_nonneg _ hu i

theorem admissible.injective (hs : admissible A s) : Function.Injective (A.comp (extend s)) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  change A (extend s z) = 0 at hz
  have he : extend s z = 0 := by
    by_contra h
    rcases descent_or_neg h with h'|h'
    · exact hs _ hz (fun i hi => le_of_eq (extend_zero _ _ _ hi).symm) h'
    exact hs _ (by rw [map_neg,hz,neg_zero])
      (fun i hi => by rw [Pi.neg_apply,extend_zero _ _ _ hi,neg_zero]) h'
  exact funext fun i => (extend_apply s z i).symm.trans (congrFun he i)

theorem exists_admissible {b : E}
    (hc : IsCompact {x : α → ℝ | 0 ≤ x ∧ A x = b})
    (hn : ∃ x : α → ℝ, 0 ≤ x ∧ A x = b) :
    ∃ s : Finset α, admissible A s ∧ ∃ z : s → ℝ, (∀ i, 0 < z i) ∧ A (extend s z) = b := by
  obtain ⟨_,_,⟨x,hx⟩,hsub,hmin,_⟩ := minimize_coords _ hc hn univ
  obtain ⟨hx₀,hxb⟩ := hsub hx
  let s := univ.filter fun i => 0 < x i
  have he : extend s (fun i => x i) = x := by
    funext i
    by_cases hi : i ∈ s
    · exact extend_apply _ (fun j => x j) ⟨i,hi⟩
    rw [extend_zero _ _ _ hi]
    exact le_antisymm (hx₀ i) (not_lt.mp fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
  refine ⟨s,?_,(fun i => x i),fun i => (mem_filter.mp i.property).2,by rw [he,hxb]⟩
  rintro d hd hd₀ ⟨i,hdi,hpre⟩
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ j, 0 ≤ x j + r * d j := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j ∈ s
    · have hcj : Continuous (fun r => x j + r * d j) := by fun_prop
      have h : 0 < x j + 0 * d j := by simpa using (mem_filter.mp hj).2
      exact ((hcj.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds h)).mono
        fun _ h' => le_of_lt h'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact add_nonneg (hx₀ j) (mul_nonneg (le_of_lt hr) (hd₀ _ hj))
  obtain ⟨r,h,hr⟩ := (hpos.and self_mem_nhdsWithin).exists
  have hy := hmin x hx (x + r • d) ⟨h,by rw [map_add,map_smul,hd,smul_zero,add_zero,hxb]⟩
    i (mem_univ _) (by intro j hj; simp [hpre j hj])
  exact (not_lt_of_ge hy) (add_lt_of_neg_right (x i) (mul_neg_of_pos_of_neg hr hdi))

end AlgebraicLifting.Ehrhart
