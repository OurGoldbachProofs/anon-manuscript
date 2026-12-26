import AlgebraicLifting.GTheorem.Generic

/-! The graded pieces in the Artinian quotient, with bases indexed by shelling steps. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem
open Finset MvPolynomial
open scoped Classical
variable {σ K T ι : Type} [Field K]

open Module

abbrev RingQ (F : T → Finset σ) (μ : ι → Poly σ K) := Poly σ K ⧸ red F μ

abbrev proj (F : T → Finset σ) (μ : ι → Poly σ K) :=
  Ideal.Quotient.mkₐ K (red F μ)

theorem proj_zero {F : T → Finset σ} {μ : ι → Poly σ K} {p : Poly σ K} :
    proj F μ p = 0 ↔ p ∈ red F μ := Ideal.Quotient.eq_zero_iff_mem

theorem proj_bind (F : T → Finset σ) (μ : ι → Poly σ K) (p : Poly ι K) :
    proj F μ (bind₁ μ p) = proj F μ (C (constantCoeff p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [bind₁_C_right,constantCoeff_C]
  | add => simp only [map_add, *]
  | mul_X p i ih =>
    rw [map_mul,bind₁_X_right,map_mul,proj_zero.mpr (rel _ _ i),map_mul,constantCoeff_X,
      mul_zero,mul_zero,map_zero,map_zero]

abbrev Step (N : T → Finset σ) (k : ℕ) := {t // (N t).card = k}

def shellBasis (F N : T → Finset σ) (μ : ι → Poly σ K) (k : ℕ)
    (t : Step N k) := proj F μ (word (N t.val).val)

def grade (F N : T → Finset σ) (μ : ι → Poly σ K) (k : ℕ) :=
  Submodule.span K (Set.range (shellBasis F N μ k))

variable {F N : T → Finset σ} {q : T → ℝ} {μ : ι → Poly σ K} {k : ℕ}
  [Fintype T] [Fintype σ] [Fintype ι]

theorem word_mem (S : Shell F N q) (hs : Parameters F μ) (w : Multiset σ) (hw : w.card = k) :
    proj F μ (word w) ∈ grade F N μ k := by
  obtain ⟨c,hc,e⟩ := straighten S hs k w hw
  have he : proj F μ (word w) = proj F μ (comb N μ c) :=
    Ideal.Quotient.eq.mpr (van_red _ _ (van_iff.mpr fun u => by rw [map_sub,e,sub_self]))
  rw [he,comb,map_sum]
  refine Submodule.sum_mem _ fun t _ => ?_
  rw [map_mul,proj_bind,mul_comm,← map_mul,← smul_eq_C_mul,map_smul]
  by_cases h : (N t).card = k
  · exact Submodule.smul_mem _ _ (Submodule.subset_span
      (Set.mem_range_self (f := shellBasis F N μ k) ⟨t,h⟩))
  rw [hc t h,zero_smul]
  exact Submodule.zero_mem _

theorem multiply_form (S : Shell F N q) (hs : Parameters F μ) (a : σ → K)
    {x : RingQ F μ} (hx : x ∈ grade F N μ k) :
    proj F μ (form a) * x ∈ grade F N μ (k+1) := by
  induction hx using Submodule.span_induction with
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
  | smul c x _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  | mem y hy =>
    obtain ⟨t,rfl⟩ := hy
    rw [shellBasis,← map_mul,form,sum_mul,map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [mul_assoc,← word_cons,← smul_eq_C_mul,map_smul]
    exact Submodule.smul_mem _ _ (word_mem S hs _ (by rw [Multiset.card_cons,card_val,t.property]))

end AlgebraicLifting.GTheorem
