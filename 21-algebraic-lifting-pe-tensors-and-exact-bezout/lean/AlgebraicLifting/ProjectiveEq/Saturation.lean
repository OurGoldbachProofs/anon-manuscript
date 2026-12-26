import AlgebraicLifting.ProjectiveEq.HomogeneousIdeal

/-! The dimension-zero projective Nullstellensatz in homogeneous coordinates. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.ProjectiveEq

open MvPolynomial MixedVolume Projective Finset

variable {ι β K : Type} [Field K] [Fintype β]

/-- Choose one homogeneous coordinate in every block. -/
abbrev SectionIndex (τ : ι → β) :=
  {k : β → β ⊕ ι // ∀ j, Sum.elim id τ (k j) = j}

def sectionMonomial {τ : ι → β} (k : SectionIndex τ) : MvPolynomial (β ⊕ ι) K :=
  ∏ j, X (k.val j)

/-- The Cox irrelevant ideal of a product of projective spaces. -/
def irrelevantIdeal (τ : ι → β) : Ideal (MvPolynomial (β ⊕ ι) K) :=
  Ideal.span (Set.range (sectionMonomial (K := K) (τ := τ)))

def InSaturation (τ : ι → β) (I : Ideal (MvPolynomial (β ⊕ ι) K))
    (q : MvPolynomial (β ⊕ ι) K) : Prop :=
  ∃ m : ℕ, ∀ r ∈ (irrelevantIdeal τ : Ideal (MvPolynomial (β ⊕ ι) K)) ^ m, r * q ∈ I

variable {τ : ι → β} {f : ι → MvPolynomial (β ⊕ ι) K} {q : MvPolynomial (β ⊕ ι) K}

theorem InSaturation.vanishes (h : InSaturation τ (Ideal.span (Set.range f)) q)
    (x : β ⊕ ι → K) (hx : IsProjectiveZero τ f x) : eval x q = 0 := by
  obtain ⟨m,hm⟩ := h
  choose k hk hn using hx.1
  let u := sectionMonomial (K := K) (τ := τ) ⟨k,hk⟩
  have hu : u ∈ irrelevantIdeal τ :=
    Ideal.subset_span (Set.mem_range_self (⟨k,hk⟩ : SectionIndex τ))
  have he : eval x u ≠ 0 := by
    rw [show u = ∏ j, (X (k j) : MvPolynomial (β ⊕ ι) K) from rfl,map_prod]
    exact prod_ne_zero_iff.mpr fun j _ => by rw [eval_X]; exact hn j
  have hI : Ideal.span (Set.range f) ≤ RingHom.ker (eval x) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hx.2 i
  have hz := RingHom.mem_ker.mp (hI (hm _ (Ideal.pow_mem_pow hu m)))
  rw [map_mul,map_pow] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ he)

variable [IsAlgClosed K] [Fintype ι] [DecidableEq β]
  {d : ι → β → ℕ} {a : β ⊕ ι → K}

theorem Covers.saturate (ha : Covers τ f a)
    (h : ∃ n : ℕ, chartProduct τ a ^ n * q ∈ Ideal.span (Set.range f)) :
    InSaturation τ (Ideal.span (Set.range f)) q := by
  obtain ⟨n,hn⟩ := h
  let I := Ideal.span (Set.range f)
  let J := Submodule.colon I (Ideal.span {q} : Ideal (MvPolynomial (β ⊕ ι) K))
  have hm (r) : r ∈ J ↔ r*q ∈ I := Ideal.mem_colon_span_singleton
  have hle : irrelevantIdeal τ ≤ J.radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨k,rfl⟩
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro x hx
    have hz (r) (hr : r ∈ J) : eval x r = 0 := by
      rw [← aeval_eq_eval]
      exact hx _ hr
    have hf (i) : eval x (f i) = 0 :=
      hz _ ((hm _).mpr (I.mul_mem_right q (Ideal.subset_span (Set.mem_range_self i))))
    rw [aeval_eq_eval,sectionMonomial,map_prod]
    by_contra he
    have hp : IsProjectiveZero τ f x := ⟨fun j => ⟨k.val j,k.property j,by
      simpa only [eval_X] using prod_ne_zero_iff.mp he j (mem_univ j)⟩,hf⟩
    have hh := hz _ ((hm _).mpr hn)
    rw [map_pow,chartProduct,map_prod] at hh
    exact pow_ne_zero n (prod_ne_zero_iff.mpr fun j _ => by rw [eval_blockForm]; exact ha _ hp j) hh
  obtain ⟨m,hM⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle (Ideal.fg_of_isNoetherianRing _)
  exact ⟨m,fun r hr => (hm r).mp (hM hr)⟩

/-- In a finite multihomogeneous complete intersection, vanishing is
equivalent to membership of the Bézout power in the saturated ideal.
The irrelevant-ideal exponent is existential. -/
theorem projective_nullstellensatz
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i)) (h : Finite (ZeroLocus τ f))
    {e : β → ℕ} (hq : BlockHomogeneous (Sum.elim id τ) e q) :
    (∀ x, IsProjectiveZero τ f x → eval x q = 0) ↔
      InSaturation τ (Ideal.span (Set.range f)) (q ^ multihomCoeff τ d) := by
  obtain ⟨a,ha⟩ := chart_of_finite h
  constructor
  · exact fun hv => ha.saturate ((ha.homogeneous_nullstellensatz hf hq).mp hv)
  intro hs x hx
  have hz := hs.vanishes x hx
  rw [map_pow] at hz
  exact eq_zero_of_pow_eq_zero hz

end AlgebraicLifting.ProjectiveEq
