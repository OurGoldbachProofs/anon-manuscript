import AlgebraicLifting.MixedVolume.LocalBezout
import AlgebraicLifting.Core.ParameterGrowth

/-! # Sharpness, including inseparable diagonal systems -/
noncomputable section
namespace AlgebraicLifting.MixedVolume
open MvPolynomial AlgebraicLifting.Core

variable {K ι : Type} [Field K]

/-- The point is an isolated zero exactly when its maximal ideal is a minimal
prime of the equations. -/
theorem isolated_iff_minimalPrime (f : ι → MvPolynomial ι K) (x : ι → K) :
    IsIsolatedZero f x ↔ pointIdeal x ∈ (Ideal.span (Set.range f)).minimalPrimes := by
  constructor
  · intro h
    refine ⟨⟨pointIdeal_prime x,Ideal.span_le.mpr ?_⟩,?_⟩
    · rintro _ ⟨i,rfl⟩; exact h.1 i
    · intro P hp hle
      exact (h.2 _ hp.1 (fun i => hp.2 (Ideal.subset_span (Set.mem_range_self i))) hle).ge
  · intro h
    refine ⟨fun i => h.1.2 (Ideal.subset_span (Set.mem_range_self i)),?_⟩
    intro P hp hf hle
    exact le_antisymm hle (h.2 ⟨hp,Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hf i)⟩ hle)

theorem isolated_of_primary {f : ι → MvPolynomial ι K} {x : ι → K}
    (h : (Ideal.span (Set.range f)).radical = pointIdeal x) :
    IsIsolatedZero f x := by
  rw [isolated_iff_minimalPrime, ← Ideal.radical_minimalPrimes,h]
  exact ⟨⟨pointIdeal_prime _,le_rfl⟩, fun _ hp _ => hp.2⟩

theorem diagonal_radical (D : ι → ℕ) (hD : ∀ i, 0 < D i) :
    (Ideal.span (Set.range (fun i => (X i : MvPolynomial ι K)^D i))).radical =
      pointIdeal (0 : ι → K) := by
  let I := Ideal.span (Set.range (fun i => (X i : MvPolynomial ι K)^D i))
  apply le_antisymm
  · apply (Ideal.radical_mono _).trans (pointIdeal_prime _).radical.le
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    simp [pointIdeal,RingHom.mem_ker,zero_pow (hD i).ne']
  let φ := Ideal.Quotient.mk I.radical
  have hg : φ = (φ.comp C).comp (eval (0 : ι → K)) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i
      simp only [RingHom.comp_apply,eval_X,Pi.zero_apply,map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ⟨D i,Ideal.subset_span (Set.mem_range_self i)⟩
  intro p hp
  change eval (0 : ι → K) p = 0 at hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change φ p = 0
  rw [hg,RingHom.comp_apply,hp,map_zero]

variable [Fintype ι]

/-- The full product can occur at just one point, even when every
exponent is divisible by the characteristic. -/
theorem diagonal_multiplicity (D : ι → ℕ) (hD : ∀ i, 0 < D i) :
    multiplicity (fun i => (X i : MvPolynomial ι K)^D i) 0 = ∏ i, D i := by
  classical
  let f := fun i => (X i : MvPolynomial ι K)^D i
  let x := (0 : ι → K)
  have hrad : (Ideal.span (Set.range f)).radical = pointIdeal x := diagonal_radical D hD
  have h := isolated_of_primary hrad
  apply le_antisymm
  · simpa only [Finset.sum_singleton] using multiplicityBezout f D
      (fun i => (totalDegree_X_pow i _).le) {x} (by simpa using h)
  let B := (i : ι) → Fin (D i)
  let q := localReduction f x
  have hker : RingHom.ker q = Ideal.span (Set.range f) := by
    have hprim := Ideal.isPrimary_of_isMaximal_radical (show (Ideal.span (Set.range f)).radical.IsMaximal
      by rw [hrad]; exact point_maximal x)
    have hdis : Disjoint ((pointIdeal x).primeCompl : Set (MvPolynomial ι K))
        ↑(Ideal.span (Set.range f)) :=
      Set.disjoint_left.mpr fun _ ha hb => ha (hrad.le (Ideal.le_radical hb))
    exact (Ideal.ext fun _ => localReduction_zero _ _ _).trans
      (IsLocalization.under_map_of_isPrimary_disjoint (pointIdeal x).primeCompl _ hprim hdis)
  have hinj : Function.Injective (smallBox D) :=
    fun u v huv => funext fun i => Fin.ext (congrArg (fun z : ι →₀ ℕ => z i) huv)
  have hind : LinearIndependent K (fun b : B => q (term (smallBox D b))) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc b
    let p := ∑ a, c a • (term (smallBox D a) : MvPolynomial ι K)
    have hp : p ∈ RingHom.ker q := by
      rw [RingHom.mem_ker]; simpa only [p, map_sum,map_smul] using hc
    let v := fun i => Finsupp.single i (D i)
    have he : Set.range f = term '' Set.range v := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun _ => X_pow_eq_monomial)
    rw [hker,he,mem_ideal_span_monomial_image] at hp
    have hz : p.coeff (smallBox D b) = 0 := by
      apply notMem_support_iff.mp
      intro hh
      obtain ⟨_,⟨i,rfl⟩,hle⟩ := hp _ hh
      exact (b i).isLt.not_ge (Finsupp.single_le_iff.mp hle)
    simpa [p,coeff_sum,term,coeff_monomial,hinj.eq_iff] using hz
  have := h.finite
  change (∏ i, D i) ≤ Module.finrank K (localIntersection f x)
  simpa [B,Fintype.card_pi] using hind.fintype_card_le_finrank

end AlgebraicLifting.MixedVolume
