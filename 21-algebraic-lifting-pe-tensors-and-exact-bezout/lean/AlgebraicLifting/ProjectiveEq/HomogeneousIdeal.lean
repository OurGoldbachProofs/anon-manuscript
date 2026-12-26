import AlgebraicLifting.ProjectiveEq.Nullstellensatz

/-! Clearing chart denominators in the original multihomogeneous ideal. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.ProjectiveEq

open MvPolynomial MixedVolume Projective Finset

variable {ι β K R : Type} [Field K] [Fintype ι] [Fintype β] [DecidableEq β]
  {τ : ι → β} {f : ι → MvPolynomial (β ⊕ ι) K} {d : ι → β → ℕ}
  {a : β ⊕ ι → K} {p : MvPolynomial (β ⊕ ι) K} {e : β → ℕ}

def chartProduct (τ : ι → β) (a : β ⊕ ι → K) :=
  ∏ j, blockForm (Sum.elim id τ) a j

theorem normalized_membership [CommRing R] [Algebra K R]
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (hp : BlockHomogeneous (Sum.elim id τ) e p)
    (φ : MvPolynomial (β ⊕ ι) K →ₐ[K] R) (hφ : ∀ i, φ (f i) = 0)
    (hu : IsUnit (φ (chartProduct τ a))) {n : ℕ} (hm : p ^ n ∈ chartIdeal τ f a) :
    φ (p ^ n) = 0 := by
  let t := Sum.elim id τ
  have hv (j : β) : IsUnit (φ (blockForm t a j)) := by
    rw [chartProduct,map_prod] at hu
    exact IsUnit.prod_univ_iff.mp hu j
  let c j : R := ↑(hv j).unit⁻¹
  have hc j : c j * φ (blockForm t a j) = 1 := (hv j).val_inv_mul
  let ψ := aeval (R := K) fun i => c (t i) * φ (X i)
  have hs : Scales t c ψ φ := fun i => aeval_X _ _
  have hI : chartIdeal τ f a ≤ RingHom.ker ψ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨(j|i),rfl⟩
    · change ψ (blockForm t a j - 1) = 0
      rw [map_sub,hs.form a,hc,map_one,sub_self]
    change ψ (f i) = 0
    rw [hs.homogeneous (hf i),hφ,mul_zero]
  have he := RingHom.mem_ker.mp (hI hm)
  have hu' : IsUnit ((∏ j, c j ^ e j) ^ n) :=
    IsUnit.pow _ (IsUnit.prod_univ_iff.mpr fun j => IsUnit.pow _ (Units.isUnit _))
  rw [map_pow,hs.homogeneous hp,mul_pow,← map_pow] at he
  exact hu'.mul_left_cancel (he.trans (mul_zero _).symm)

theorem homogeneous_membership
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (hp : BlockHomogeneous (Sum.elim id τ) e p)
    {n : ℕ} (hm : p ^ n ∈ chartIdeal τ f a) :
    ∃ m : ℕ, chartProduct τ a ^ m * p ^ n ∈ Ideal.span (Set.range f) := by
  let I := Ideal.span (Set.range f)
  let B := MvPolynomial (β ⊕ ι) K ⧸ I
  let q := Ideal.Quotient.mk I
  let z := q (chartProduct τ a)
  let A := Localization.Away z
  let φ := (IsScalarTower.toAlgHom K B A).comp (Ideal.Quotient.mkₐ K I)
  have hφ (i : ι) : φ (f i) = 0 := by
    change algebraMap B A (Ideal.Quotient.mk I (f i)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show f i ∈ I from
      Ideal.subset_span (Set.mem_range_self i)),map_zero]
  have hu : IsUnit (φ (chartProduct τ a)) :=
    IsLocalization.Away.algebraMap_isUnit (S := A) z
  have hz : algebraMap B A (q (p ^ n)) = 0 := normalized_membership hf hp φ hφ hu hm
  obtain ⟨⟨w,hw⟩,he⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers z) A _).mp hz
  obtain ⟨m,rfl⟩ := (Submonoid.mem_powers_iff w z).mp hw
  refine ⟨m,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_mul,map_pow]
  exact he

theorem Covers.homogeneous_nullstellensatz [IsAlgClosed K] (ha : Covers τ f a)
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (hp : BlockHomogeneous (Sum.elim id τ) e p) :
    (∀ x, IsProjectiveZero τ f x → eval x p = 0) ↔
      ∃ m : ℕ, chartProduct τ a ^ m * p ^ multihomCoeff τ d ∈ Ideal.span (Set.range f) := by
  constructor
  · exact fun h => homogeneous_membership hf hp ((ha.projective_nullstellensatz hf hp).mp h)
  rintro ⟨m,hm⟩ x hx
  have hI : Ideal.span (Set.range f) ≤ RingHom.ker (eval x) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hx.2 i
  have he := RingHom.mem_ker.mp (hI hm)
  rw [map_mul,map_pow,map_pow,chartProduct,map_prod] at he
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _
    (prod_ne_zero_iff.mpr fun j _ => by rw [eval_blockForm]; exact ha _ hx j)))

end AlgebraicLifting.ProjectiveEq
