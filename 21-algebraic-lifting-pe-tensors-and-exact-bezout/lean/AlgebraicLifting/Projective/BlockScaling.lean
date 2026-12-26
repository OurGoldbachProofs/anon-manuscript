import AlgebraicLifting.MixedVolume.BlockProjective

/-! # Block scaling in commutative algebras, including nonreduced local rings -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Projective

open MvPolynomial MixedVolume

open Finset
variable {γ β K R : Type} [Field K] [CommRing R] [Algebra K R]
  [DecidableEq β] [Fintype γ] {t : γ → β}
  {φ ψ : MvPolynomial γ K →ₐ[K] R} {c : β → R}

/-- Two algebra-valued points related by block scaling. -/
def Scales (t : γ → β) (c : β → R) (φ ψ : MvPolynomial γ K →ₐ[K] R) : Prop :=
  ∀ i, φ (X i) = c (t i) * ψ (X i)

theorem Scales.form (h : Scales t c φ ψ) (a : γ → K) (j : β) :
    φ (blockForm t a j) = c j * ψ (blockForm t a j) := by
  simp only [blockForm, map_sum, map_mul, algHom_C, mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : t i = j
  · rw [h i, hi, mul_left_comm]
  simp [blockWeight,hi]

theorem Scales.homogeneous [Fintype β] (h : Scales t c φ ψ)
    {p : MvPolynomial γ K} {d : β → ℕ} (hp : BlockHomogeneous t d p) :
    φ p = (∏ j, c j ^ d j) * ψ p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => arg 2; rw [p.as_sum]
  rw [map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [aeval_unique φ, aeval_unique ψ, aeval_monomial, aeval_monomial,
    Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
  have he : (∏ i, c (t i) ^ m i) = ∏ j, c j ^ d j := by
    rw [← Fintype.prod_fiberwise t (fun i => c (t i) ^ m i)]
    refine prod_congr rfl fun j _ => ?_
    have hj (i : {i // t i = j}) : t i = j := i.property
    simp only [hj, prod_pow_eq_pow_sum, ← blockWeight_sum, hp j (mem_support_iff.mp hm)]
  unfold Scales at h
  simp only [Function.comp_apply, h, mul_pow, prod_mul_distrib, he]
  ring

theorem proportional_form {x y : γ → K} (h : Proportional t x y)
    (a : γ → K) (i : γ) :
    chartSum t a y (t i) * x i = chartSum t a x (t i) * y i := by
  rw [chartSum, chartSum, sum_mul, sum_mul]
  apply sum_congr rfl
  intro k _
  by_cases he : t k = t i
  · rw [mul_assoc, mul_comm (y k), h i k he.symm, ← mul_assoc]
  simp [blockWeight, he]

theorem admissible {x b : γ → K} (h : ∀ j, chartSum t b x j = 1) (j : β) :
    ∃ i, t i = j ∧ x i ≠ 0 := by
  by_contra! hz
  have he : chartSum t b x j = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases hi : t i = j
    · rw [hz i hi, mul_zero]
    simp [blockWeight, hi]
  exact one_ne_zero ((h j).symm.trans he)

/-- A chart containing one representative contains every representative
of the same projective point. -/
theorem proportional_open {x y a b : γ → K} (h : Proportional t x y)
    (hx : ∀ j, chartSum t a x j = 1) (hy : ∀ j, chartSum t b y j = 1)
    (j : β) : chartSum t a y j ≠ 0 := by
  obtain ⟨i,hi,hn⟩ := admissible hy j
  intro he
  have hp := proportional_form h a i
  rw [hi, he, hx, zero_mul, one_mul] at hp
  exact hn hp.symm

end AlgebraicLifting.Projective
