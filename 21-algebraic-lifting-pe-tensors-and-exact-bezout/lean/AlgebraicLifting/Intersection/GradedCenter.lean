import AlgebraicLifting.Intersection.GradedRing

/-! # Centering a valuation on a homogeneous chart -/
noncomputable section
namespace AlgebraicLifting.Intersection.Graded
open IsLocalRing MvPolynomial MixedVolume

theorem center {R L : Type} [CommRing R] [Field L] (φ : R →+* L)
    (hφ : Function.Injective φ) (M : Ideal R) [M.IsPrime] :
    ∃ A : ValuationSubring L, (∀ a, A.valuation (φ a) ≤ 1) ∧
      ∀ a, a ∈ M ↔ A.valuation (φ a) < 1 := by
  let T := Localization.AtPrime M
  have hu (s : M.primeCompl) : IsUnit (φ s) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hφ).mpr (fun h => s.property (h ▸ M.zero_mem)))
  let ψ : T →+* L := IsLocalization.lift hu
  obtain ⟨A,hA,h⟩ := exists_factor_valuationRing ψ
  let ρ : T →+* A := ψ.codRestrict A.toSubring hA
  let : IsLocalHom ρ := h
  have he (a : R) : ψ (algebraMap R T a) = φ a := IsLocalization.lift_eq hu a
  refine ⟨A, fun a => (A.valuation_le_one_iff _).mpr (he a ▸ hA _), fun a => ?_⟩
  rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff T M a,
    ← maximalIdeal_comap ρ, Ideal.mem_comap,
    A.valuation_lt_one_iff, ← he]
  rfl

variable {β ι K L : Type} [Fintype β] [Field K] [Field L] [Algebra K L]
    (P : β → MixedVolume.Poly ι)

def chartMap (φ : Ambient β ι K →ₐ[K] L) : ring P K →ₐ[K] L :=
  φ.comp (ring P K).val

def coord (φ : Ambient β ι K →ₐ[K] L) (i : ι) := φ (C (X i))

theorem chart_row (φ : Ambient β ι K →ₐ[K] L) (j : β) {p : MvPolynomial ι K}
    (hp : p ∈ MixedVolume.slice K (P j).body) :
    chartMap P φ (row P hp) = φ (X j) * aeval (coord φ) p := by
  have he : φ (C p) = aeval (coord φ) p := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C, ← φ.commutes c, IsScalarTower.algebraMap_apply K (MvPolynomial ι K)
        (Ambient β ι K), MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
    | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
    | mul_X p j hp => rw [map_mul,map_mul,map_mul,hp,aeval_X]; rfl
  rw [← he, ← map_mul]
  change φ (monomial (step j) p) = _
  rw [MvPolynomial.X, step, ← monomial_zero', monomial_mul_monomial, add_zero, one_mul]

theorem chart_atom [Fintype ι] (φ : Ambient β ι K →ₐ[K] L) (j : β)
    {u : ι → ℕ} (hu : embed u ∈ (P j).body) :
    chartMap P φ (row P (i := j) (atom_mem K hu)) =
      φ (X j) * ∏ i, coord φ i ^ u i := by
  rw [chart_row, atom, Core.term, aeval_monomial,
    Finsupp.prod_fintype _ _ (by simp), map_one, one_mul]
  simp

theorem chart_center (M : Ideal (ring P K)) [M.IsPrime] (φ : Ambient β ι K →ₐ[K] L)
    (hφ : Function.Injective φ) :
    ∃ A : ValuationSubring L, A.valuation.IsTrivialOn K ∧
      (∀ a, A.valuation (chartMap P φ a) ≤ 1) ∧
      ∀ a, a ∈ M ↔ A.valuation (chartMap P φ a) < 1 := by
  obtain ⟨A,hle,he⟩ := center (R := ↥(ring P K)) (L := L) (chartMap P φ).toRingHom
    (fun _ _ e => Subtype.ext (hφ e)) M
  refine ⟨A, ⟨fun c hc => ?_⟩, hle, he⟩
  rw [← (chartMap P φ).commutes]
  apply le_antisymm (hle _)
  apply le_of_not_gt
  intro h
  exact (inferInstance : M.IsPrime).ne_top (M.eq_top_of_isUnit_mem ((he _).mpr h)
    ((isUnit_iff_ne_zero.mpr hc).map (algebraMap K (ring P K))))

end AlgebraicLifting.Intersection.Graded
