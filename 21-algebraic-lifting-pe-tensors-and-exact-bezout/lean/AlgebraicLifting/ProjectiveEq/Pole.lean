import AlgebraicLifting.ProjectiveEq.Locus
import AlgebraicLifting.Intersection.FaceFinite

/-! A pole of a chart coordinate produces a projective solution outside the chart. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.ProjectiveEq

open MvPolynomial MixedVolume Projective Intersection IsLocalRing Finset

variable {ι β γ K E : Type} [Field K] [Field E] [Algebra K E]
  [Fintype γ] [Fintype ι] [Fintype β] [DecidableEq β]
  {τ : ι → β} {f : ι → MvPolynomial (β ⊕ ι) K} {d : ι → β → ℕ}
  {a : β ⊕ ι → K}

omit [Fintype γ] in
theorem subtype_eval (A : ValuationSubring E) [A.valuation.IsTrivialOn K]
    (u : γ → A) (p : MvPolynomial γ K) :
    A.subtype (aeval u p) = aeval (fun i => (u i : E)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C,aeval_C]; rfl
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p j hp => rw [map_mul,map_mul,hp,map_mul,aeval_X,aeval_X]; rfl

omit [Algebra K E] [Fintype β] in
theorem block_maximum (A : ValuationSubring E)
    {t : γ → β} (y : γ → E) (hy : ∀ j, ∃ i, t i = j ∧ y i ≠ 0) :
    ∃ k : β → γ, (∀ j, t (k j) = j) ∧ (∀ j, y (k j) ≠ 0) ∧
      ∀ i, A.valuation (y i) ≤ A.valuation (y (k (t i))) := by
  choose r hr hn using hy
  choose k hk hm using fun j => (univ.filter fun i => t i = j).exists_max_image
    (fun i => A.valuation (y i)) ⟨r j,mem_filter.mpr ⟨mem_univ _,hr j⟩⟩
  refine ⟨k, fun j => (mem_filter.mp (hk j)).2, fun j => ?_,
    fun i => hm (t i) i (mem_filter.mpr ⟨mem_univ _,rfl⟩)⟩
  apply A.valuation.ne_zero_iff.mp
  exact (lt_of_lt_of_le (pos_iff_ne_zero.mpr (A.valuation.ne_zero_iff.mpr (hn j)))
    (hm j (r j) (mem_filter.mpr ⟨mem_univ _,hr j⟩))).ne'

omit [Fintype β] in
theorem chart_nonzero {t : γ → β} {c : γ → K} {y : γ → E}
    (hy : ∀ j, aeval y (blockForm t c j) = 1) (j : β) : ∃ i, t i = j ∧ y i ≠ 0 := by
  by_contra! hh
  apply one_ne_zero (α := E)
  rw [← hy j,blockForm,map_sum]
  apply sum_eq_zero
  intro i _
  by_cases hi : t i = j
  · rw [map_mul,aeval_X,hh i hi,mul_zero]
  simp [blockWeight,hi]

variable [IsAlgClosed K]

/-- Descent from a field extension only needs a single coordinate
fixed to one in each block. -/
theorem Covers.extension (ha : Covers τ f a) (y : β ⊕ ι → E)
    (k : β → β ⊕ ι) (hk : ∀ j, Sum.elim id τ (k j) = j)
    (hu : ∀ j, y (k j) = 1) (hf : ∀ i, aeval y (f i) = 0)
    (j : β) : aeval y (blockForm (Sum.elim id τ) a j) ≠ 0 := by
  let φ := aeval (R := K) y
  obtain ⟨M,hM,hsub⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top φ)
  obtain ⟨z,hz⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
  have ht (p : MvPolynomial (β ⊕ ι) K) (hp : aeval y p = 0) : eval z p = 0 := by
    rw [← aeval_eq_eval,← mem_vanishingIdeal_singleton_iff, ← hz]
    exact hsub hp
  have hn (l : β) : z (k l) ≠ 0 := by
    have he := ht (X (k l) - 1) (by simp [hu])
    rw [map_sub,eval_X,map_one,sub_eq_zero] at he
    exact he ▸ one_ne_zero
  intro he
  exact ha z ⟨fun l => ⟨k l,hk l,hn l⟩,fun i => ht _ (hf i)⟩ j
    (by rw [← eval_blockForm]; exact ht _ he)

theorem Covers.algebraic (ha : Covers τ f a)
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (y : β ⊕ ι → E) (hy : ∀ i, aeval y (chartRows (Sum.elim id τ) f a i) = 0)
    (r : β ⊕ ι) : IsAlgebraic K (y r) := by
  by_contra ht
  let t := Sum.elim id τ
  have hd (j) : aeval y (blockForm t a j) = 1 := by
    have h : aeval y (blockForm t a j - 1) = 0 := hy (.inl j)
    rwa [map_sub,map_one,sub_eq_zero] at h
  obtain ⟨A,hA,hpole⟩ := exists_pole ht
  obtain ⟨k,hk,hn,hm⟩ := block_maximum A y (chart_nonzero hd)
  let c j := (y (k j))⁻¹
  have hv (i) : A.valuation (c (t i) * y i) ≤ 1 := by
    unfold c
    rw [mul_comm, ← div_eq_mul_inv,map_div₀]
    exact (div_le_one₀ (pos_iff_ne_zero.mpr (A.valuation.ne_zero_iff.mpr (hn _)))).mpr (hm i)
  let u (i) : A := ⟨c (t i) * y i,A.mem_of_valuation_le_one _ (hv i)⟩
  have hu (j) : u (k j) = 1 := by
    apply Subtype.ext
    change c (t (k j)) * y (k j) = 1
    rw [hk]
    exact inv_mul_cancel₀ (hn j)
  have hs : Scales t c (aeval (R := K) fun i => (u i : E)) (aeval y) :=
    fun i => by rw [aeval_X,aeval_X]
  have he (i) : aeval (fun i => residue A (u i)) (f i) = 0 := by
    have hz : aeval y (f i) = 0 := hy (.inr i)
    have hz' : aeval u (f i) = 0 := by
      apply Subtype.ext
      change A.subtype (aeval u (f i)) = 0
      rw [subtype_eval,hs.homogeneous (hf i),hz,mul_zero]
    rw [← residue_aeval,hz',map_zero]
  apply ha.extension (fun i => residue A (u i)) k hk (fun j => by rw [hu,map_one]) he (t r)
  rw [← residue_aeval,residue_eq_zero_iff,A.valuation_lt_one_iff]
  change A.valuation (A.subtype (aeval u (blockForm t a (t r)))) < 1
  rw [subtype_eval,hs.form a,hd,mul_one]
  unfold c
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ (hpole.trans_le (hm r))

end AlgebraicLifting.ProjectiveEq
