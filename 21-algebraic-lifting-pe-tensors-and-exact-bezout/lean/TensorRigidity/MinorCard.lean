import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TensorRigidity.Minor

open Matrix Finset

open scoped Pointwise
variable {K E ι : Type*} [Field K]

/-- Constants and the chosen coordinate functions. -/
def stage (y : ι → E → K) : Submodule K (E → K) :=
  Submodule.span K (Set.range (fun i : Option ι => i.elim 1 y))

theorem one_stage (y : ι → E → K) : (1 : E → K) ∈ stage y :=
  Submodule.subset_span ⟨none, rfl⟩

theorem coord_stage (y : ι → E → K) (i : ι) : y i ∈ stage y :=
  Submodule.subset_span ⟨some i, rfl⟩

theorem stage_linear (y : ι → E → K)
    (hy : Function.Injective fun t => fun i => y i t) {t x : E} (hne : x ≠ t) :
    ∃ g ∈ stage y, g t = 1 ∧ g x = 0 := by
  have he : ∃ i, y i t ≠ y i x := by
    by_contra! h
    exact hne (hy (funext h)).symm
  obtain ⟨i, hi⟩ := he
  refine ⟨(y i t - y i x)⁻¹ • (y i - y i x • (1 : E → K)), ?_, ?_, ?_⟩
  · exact (stage y).smul_mem _ ((stage y).sub_mem (coord_stage y i)
      ((stage y).smul_mem _ (one_stage y)))
  · simp [sub_ne_zero.mpr hi]
  · simp

theorem stage_stable_product (y : ι → E → K) (L : ℕ) (h : stage y ^ (L + 1) ≤ stage y ^ L)
    {α : Type*} (s : Finset α) (v : α → E → K) (hv : ∀ a, v a ∈ stage y) :
    (∏ a ∈ s, v a) ∈ stage y ^ L := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    have h₁ := pow_le_pow_left' (Submodule.one_le.mpr (one_stage y)) L
    rw [one_pow, Submodule.one_le] at h₁
    exact h₁
  | @insert x s hx ih =>
    rw [prod_insert hx, mul_comm]
    apply h
    rw [pow_succ]
    exact Submodule.mul_mem_mul ih (hv x)

theorem stage_full [Fintype E] (y : ι → E → K)
    (hy : Function.Injective fun t => fun i => y i t) (L : ℕ)
    (h : stage y ^ (L + 1) ≤ stage y ^ L) : stage y ^ L = ⊤ := by
  classical
  rw [eq_top_iff, ← (Pi.basisFun K E).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨t, rfl⟩
  have he : ∀ x, ∃ g ∈ stage y, g t = 1 ∧ (x ≠ t → g x = 0) := by
    intro x
    by_cases hx : x = t
    · exact ⟨1, one_stage y, rfl, fun hh => (hh hx).elim⟩
    obtain ⟨g, hg, ht, hx'⟩ := stage_linear y hy hx
    exact ⟨g, hg, ht, fun _ => hx'⟩
  choose v hv ht hx using he
  have hm := stage_stable_product y L h univ v hv
  have hd : ∏ x, v x = Pi.basisFun K E t := by
    funext r
    rw [Pi.basisFun_apply, Pi.single_apply, Finset.prod_apply]
    split
    · rename_i hr
      simp [hr, ht]
    · rename_i hr
      exact prod_eq_zero (mem_univ r) (hx r hr)
  rw [hd] at hm
  exact hm

theorem stage_monomials (y : ι → E → K) (L : ℕ) :
    stage y ^ L ≤ Submodule.span K (Set.range (fun s : Sym (Option ι) L =>
      (s.1.map (fun i => i.elim 1 y)).prod)) := by
  rw [stage, Submodule.span_pow]
  apply Submodule.span_mono
  intro z hz
  obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.mp hz
  choose g hg using hf
  refine ⟨⟨(List.ofFn g : Multiset (Option ι)), by simp⟩, ?_⟩
  change ((List.ofFn g : Multiset (Option ι)).map (fun i => i.elim 1 y)).prod = _
  rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
  exact prod_congr rfl (fun i _ => hg i)

/-- Once the evaluated filtration stabilizes, symmetric monomials of exactly
degree `L` in the augmented coordinates span all functions. -/
theorem card_of_stage [Fintype E] [Fintype ι] (y : ι → E → K)
    (hy : Function.Injective fun t => fun i => y i t) (L : ℕ)
    (h : stage y ^ (L + 1) ≤ stage y ^ L) :
    Fintype.card E ≤ (Fintype.card ι + L).choose L := by
  classical
  have he := stage_monomials y L
  rw [stage_full y hy L h, top_le_iff] at he
  have hr := finrank_le_of_span_eq_top he
  rw [Module.finrank_pi, Sym.card_sym_eq_choose, Fintype.card_option] at hr
  rw [show Fintype.card ι + 1 + L - 1 = Fintype.card ι + L by omega] at hr
  exact hr

end TensorRigidity.Minor
