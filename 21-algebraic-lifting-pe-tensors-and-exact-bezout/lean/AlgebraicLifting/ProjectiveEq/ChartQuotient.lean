import AlgebraicLifting.ProjectiveEq.Equality
import AlgebraicLifting.Intersection.TorusSaturation

/-! The algebra of a covering chart is the product of its local intersection algebras. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.ProjectiveEq

open MvPolynomial MixedVolume Projective Intersection Finset

variable {γ ι β K : Type} [Field K] [IsAlgClosed K]

theorem local_membership [Fintype γ] (g : γ → MvPolynomial γ K) (p : MvPolynomial γ K) :
    p ∈ Ideal.span (Set.range g) ↔
      ∀ y, (∀ i, eval y (g i) = 0) → localReduction g y p = 0 := by
  constructor
  · intro hp y _
    exact (localReduction_zero _ _ _).mpr (Ideal.mem_map_of_mem _ hp)
  intro h
  let I := Ideal.span (Set.range g)
  let J := Submodule.colon I (Ideal.span {p} : Ideal (MvPolynomial γ K))
  have hm (q : MvPolynomial γ K) : q ∈ J ↔ q*p ∈ I := Ideal.mem_colon_span_singleton
  have hr : (1 : MvPolynomial γ K) ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro y hy
    have hz (q) (hq : q ∈ J) : eval y q = 0 := by
      rw [← aeval_eq_eval]
      exact hy _ hq
    have hu (i) : eval y (g i) = 0 :=
      hz _ ((hm _).mpr (I.mul_mem_right p (Ideal.subset_span (Set.mem_range_self i))))
    obtain ⟨q,hq,he⟩ := local_multiplier g p y (h y hu)
    exact (hq (hz q ((hm q).mpr he))).elim
  obtain ⟨m,h₁⟩ := Ideal.mem_radical_iff.mp hr
  rw [one_pow] at h₁
  simpa only [one_mul] using (hm _).mp h₁

theorem product_local [Fintype γ] (g : γ → MvPolynomial γ K) (S : Finset (γ → K))
    (hS : ∀ y, y ∈ S ↔ ∀ i, eval y (g i) = 0)
    (hi : ∀ y ∈ S, IsIsolatedZero g y) :
    Nonempty ((MvPolynomial γ K ⧸ Ideal.span (Set.range g)) ≃ₐ[K]
      ((y : S) → localIntersection g y.val)) := by
  let φ := AlgHom.pi (fun y : S => localReduction g y.val)
  have hs : Function.Surjective φ := by
    intro v
    obtain ⟨p,hp⟩ := localInterpolation g (fun y : S => y.val) Subtype.val_injective
      (fun y => hi y.val y.property) v
    exact ⟨p,funext hp⟩
  have he : Ideal.span (Set.range g) = RingHom.ker φ := by
    ext p
    rw [local_membership,RingHom.mem_ker]
    constructor
    · exact fun h => funext fun y => h y.val ((hS _).mp y.property)
    exact fun h y hy => congrFun h ⟨y,(hS _).mpr hy⟩
  exact ⟨(Ideal.quotientEquivAlgOfEq K he).trans (Ideal.quotientKerAlgEquivOfSurjective hs)⟩

omit [IsAlgClosed K] in
theorem product_dimension {A S : Type} [CommRing A] [Algebra K A] [Fintype S]
    (V : S → Type) [∀ y, CommRing (V y)] [∀ y, Algebra K (V y)]
    [∀ y, Module.Finite K (V y)] (e : A ≃ₐ[K] ((y : S) → V y)) :
    Module.Finite K A ∧ Module.finrank K A = ∑ y, Module.finrank K (V y) := by
  have _ : ∀ y, Module.Free K (V y) := fun _ => inferInstance
  exact ⟨Module.Finite.equiv e.symm.toLinearEquiv,
    e.toLinearEquiv.finrank_eq.trans (Module.finrank_pi_fintype K)⟩

variable [Fintype ι] [Fintype β] [DecidableEq β]
  {τ : ι → β} {f : ι → MvPolynomial (β ⊕ ι) K} {d : ι → β → ℕ}
  {a : β ⊕ ι → K}

abbrev chartIdeal (τ : ι → β) (f : ι → MvPolynomial (β ⊕ ι) K) (a : β ⊕ ι → K) :=
  Ideal.span (Set.range (chartRows (Sum.elim id τ) f a))

abbrev chartAlgebra (τ : ι → β) (f : ι → MvPolynomial (β ⊕ ι) K) (a : β ⊕ ι → K) :=
  MvPolynomial (β ⊕ ι) K ⧸ chartIdeal τ f a

theorem Covers.quotient (ha : Covers τ f a)
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i)) :
    Module.Finite K (chartAlgebra τ f a) ∧
      Module.finrank K (chartAlgebra τ f a) = multihomCoeff τ d := by
  classical
  let g := chartRows (Sum.elim id τ) f a
  obtain ⟨S,hS,hm⟩ := ha.chart_equality hf
  have hi (x) (hx : x ∈ S) : IsIsolatedZero g x := ha.isolated hf ((hS _).mp hx)
  obtain ⟨e⟩ := product_local g S hS hi
  have _ : ∀ y : S, Module.Finite K (localIntersection g y.val) :=
    fun y => (hi _ y.property).finite
  obtain ⟨h,h'⟩ := product_dimension (fun y : S => localIntersection g y.val) e
  refine ⟨h,h'.trans ?_⟩
  rw [univ_eq_attach]
  exact (sum_attach S (multiplicity g)).trans hm

end AlgebraicLifting.ProjectiveEq
