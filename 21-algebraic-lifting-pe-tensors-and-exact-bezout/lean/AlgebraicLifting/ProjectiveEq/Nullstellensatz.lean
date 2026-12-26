import Mathlib.LinearAlgebra.Eigenspace.Zero
import AlgebraicLifting.ProjectiveEq.ChartQuotient

/-! Dimension-zero Nullstellensatz with an explicit Bézout exponent in any covering chart. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.ProjectiveEq

open MvPolynomial MixedVolume Projective Finset

variable {γ ι β K : Type} [Field K]

theorem nilpotent_length (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A]
    [Module.Finite K A] {u : A} (hu : IsNilpotent u) : u ^ Module.finrank K A = 0 := by
  have hn := hu.map (Algebra.lmul K A)
  apply Algebra.lmul_injective (R := K)
  rw [map_pow,map_zero]
  simpa only [hn.charpoly_eq_X_pow_finrank,map_pow,Polynomial.aeval_X] using
    LinearMap.aeval_self_charpoly ((Algebra.lmul K A) u)

theorem finite_length_power {I : Ideal (MvPolynomial γ K)} {p : MvPolynomial γ K}
    (h : Module.Finite K (MvPolynomial γ K ⧸ I)) (hp : p ∈ I.radical) :
    p ^ Module.finrank K (MvPolynomial γ K ⧸ I) ∈ I := by
  have hn : IsNilpotent (Ideal.Quotient.mk I p) := by
    obtain ⟨m,hm⟩ := Ideal.mem_radical_iff.mp hp
    exact ⟨m,by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hm⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_pow]
  exact nilpotent_length K hn

variable [IsAlgClosed K] [Fintype ι] [Fintype β] [DecidableEq β]
  {τ : ι → β} {f : ι → MvPolynomial (β ⊕ ι) K} {d : ι → β → ℕ}
  {a : β ⊕ ι → K}

theorem Covers.chart_nullstellensatz (ha : Covers τ f a)
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i)) (p : MvPolynomial (β ⊕ ι) K) :
    (∀ x, (∀ i, eval x (chartRows (Sum.elim id τ) f a i) = 0) → eval x p = 0) ↔
      p ^ multihomCoeff τ d ∈ chartIdeal τ f a := by
  constructor
  · intro hp
    obtain ⟨h,he⟩ := ha.quotient hf
    rw [← he]
    apply finite_length_power h
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro x hx
    rw [aeval_eq_eval]
    apply hp
    intro i
    rw [← aeval_eq_eval]
    exact hx _ (Ideal.subset_span (Set.mem_range_self i))
  intro hp x hx
  have h : chartIdeal τ f a ≤ RingHom.ker (eval x) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hx i
  have he := RingHom.mem_ker.mp (h hp)
  rw [map_pow] at he
  exact eq_zero_of_pow_eq_zero he

/-- For a multihomogeneous test polynomial, vanishing on projective points
is equivalent to a single ideal membership with a uniform exponent.
If the intersection number is zero, this asserts that the chart ideal is the unit ideal. -/
theorem Covers.projective_nullstellensatz (ha : Covers τ f a)
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    {p : MvPolynomial (β ⊕ ι) K} {e : β → ℕ}
    (hp : BlockHomogeneous (Sum.elim id τ) e p) :
    (∀ x, IsProjectiveZero τ f x → eval x p = 0) ↔
      p ^ multihomCoeff τ d ∈ chartIdeal τ f a := by
  rw [← ha.chart_nullstellensatz hf]
  constructor
  · exact fun h x hx => h x (of_chart hx)
  intro h x hx
  have hy := h _ (normalize_zero hf (ha x hx) hx)
  rw [Projective.normalize,hp.eval_rescale] at hy
  exact (mul_eq_zero.mp hy).resolve_left (prod_ne_zero_iff.mpr
    fun j _ => pow_ne_zero _ (inv_ne_zero (ha _ hx j)))

theorem finite_nullstellensatz
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i)) (h : Finite (ZeroLocus τ f)) :
    ∃ a, Covers τ f a ∧ ∀ (p : MvPolynomial (β ⊕ ι) K) (e : β → ℕ),
      BlockHomogeneous (Sum.elim id τ) e p →
      ((∀ x, IsProjectiveZero τ f x → eval x p = 0) ↔
        p ^ multihomCoeff τ d ∈ chartIdeal τ f a) := by
  obtain ⟨a,ha⟩ := chart_of_finite h
  exact ⟨a,ha,fun _ _ => ha.projective_nullstellensatz hf⟩

end AlgebraicLifting.ProjectiveEq
