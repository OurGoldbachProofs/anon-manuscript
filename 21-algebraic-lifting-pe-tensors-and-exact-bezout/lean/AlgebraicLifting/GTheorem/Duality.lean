import AlgebraicLifting.GTheorem.Grading

/-! Complementary words give triangular tests and Poincaré duality. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem
open Finset MvPolynomial
open scoped Classical
variable {σ K T ι : Type} [Field K]

open Module
variable {F N : T → Finset σ} {q : T → ℝ} {μ : ι → Poly σ K} {k : ℕ}

def Top (F : T → Finset σ) (μ : ι → Poly σ K) : Prop :=
  ∀ t, word (F t).val ∉ red F μ

theorem triangular (S : Shell F N q) {t u : T} (hne : u ≠ t) (hle : q u ≤ q t) :
    proj F μ (word (F t \ N t).val) * proj F μ (word (N u).val) = 0 := by
  rw [← map_mul,← word_add,proj_zero]
  apply van_red
  apply word_out
  rintro ⟨z,hz⟩
  have h₁ : F t \ N t ⊆ F z := fun a ha => hz (Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl ha)))
  have h₂ : N u ⊆ F z := fun a ha => hz (by simp [ha])
  by_cases he : z = t
  · subst z
    exact hle.not_gt (S.down _ _ h₂ hne.symm)
  have ht := S.up _ _ h₁ he
  by_cases e : z = u
  · exact hle.not_gt (e ▸ ht)
  exact (ht.trans (S.down _ _ h₂ e)).not_ge hle

theorem pair_top (S : Shell F N q) (ht : Top F μ) (t : T) :
    proj F μ (word (F t \ N t).val) * proj F μ (word (N t).val) ≠ 0 := by
  rw [← map_mul,word_val,word_val,← prod_union sdiff_disjoint,
    sdiff_union_of_subset (S.sub t),← word_val]
  exact mt proj_zero.mp (ht t)

variable [Fintype T]

theorem detect (S : Shell F N q) (ht : Top F μ) (c : Step N k → K)
    (h : ∀ t : Step N k, proj F μ (word (F t.val \ N t.val).val) *
      (∑ u, c u • shellBasis F N μ k u) = 0) (z : Step N k) : c z = 0 := by
  by_contra hz
  obtain ⟨t,ht',hm⟩ := exists_max_image (univ.filter fun u => c u ≠ 0)
    (fun u => q u.val) ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  have e := h t
  rw [mul_sum,sum_eq_single_of_mem t (mem_univ _)] at e
  · rw [mul_smul_comm] at e
    exact (smul_ne_zero (mem_filter.mp ht').2 (pair_top S ht t.val)) e
  intro u hu hne
  by_cases he : c u = 0
  · rw [he,zero_smul,mul_zero]
  rw [mul_smul_comm,shellBasis,triangular S (fun e => hne (Subtype.ext e))
    (hm u (mem_filter.mpr ⟨hu,he⟩)),smul_zero]

theorem shell_independent (S : Shell F N q) (ht : Top F μ) (k : ℕ) :
    LinearIndependent K (shellBasis F N μ k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  exact detect S ht c (fun _ => by rw [hc,mul_zero])

theorem perfect (S : Shell F N q) (ht : Top F μ)
    {x : RingQ F μ} (hx : x ∈ grade F N μ k)
    (h : ∀ t : Step N k, proj F μ (word (F t.val \ N t.val).val) * x = 0) :
    x = 0 := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  simp only [detect S ht c h,zero_smul,sum_const_zero]

end AlgebraicLifting.GTheorem
