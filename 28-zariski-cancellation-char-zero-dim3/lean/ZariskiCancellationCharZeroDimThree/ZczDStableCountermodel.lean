import ZariskiCancellationCharZeroDimThree.ZczDFactorization
import ZariskiCancellationCharZeroDimThree.ZczLStability

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

theorem obstruction_irreducible {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {a : A} (ha : Irreducible a) (hn : ¬ Prime a) (σ : Type) :
    IsEmpty (A ≃ₐ[k] MvPolynomial σ k) := by
  refine ⟨fun e => hn ((MulEquiv.prime_iff e).mp ?_)⟩
  exact irreducible_iff_prime.mp ((MulEquiv.irreducible_iff e).mpr ha)

theorem A₁_not_polynomial (k : Type) [Field k] [NeZero (2 : k)] (σ : Type) :
    IsEmpty (A₁ k ≃ₐ[k] MvPolynomial σ k) :=
  obstruction_irreducible (x_irreducible k) (x_not_prime k) σ

theorem A₁_cylinder_not_polynomial (k : Type) [Field k] [NeZero (2 : k)] (σ : Type) :
    IsEmpty (Polynomial (A₁ k) ≃ₐ[k] MvPolynomial σ k) := by
  let : IsDomain (A₁ k) := surface_domain k 1
  exact obstruction_irreducible (k := k) (A := Polynomial (A₁ k))
    (irreducible_constant (x_irreducible k)) (fun h => x_not_prime k
      (Polynomial.prime_C_iff.mp h)) σ

theorem A₂_cylinder_not_polynomial (k : Type) [Field k] [NeZero (2 : k)] (σ : Type) :
    IsEmpty (Polynomial (A₂ k) ≃ₐ[k] MvPolynomial σ k) :=
  ⟨fun e => (A₁_cylinder_not_polynomial k σ).false ((cylinderField k).trans e)⟩

theorem axis_lnd_nonzero (k : Type) [Field k] : dX k ≠ 0 := by
  intro h
  have hz := dX_on_z k
  rw [h] at hz
  exact x_nonzero k hz.symm

theorem A₁_cylinder_DK (k : Type) [Field k] : DK k (Polynomial (A₁ k)) = ⊤ := by
  let : IsDomain (A₁ k) := surface_domain k 1
  exact DK_cylinder (axis_lnd_nonzero k) (dX_isLND k)

variable (k : Type) [Field k] [CharZero k]

theorem A₂_cylinder_ML : ML k (Polynomial (A₂ k)) = ⊥ :=
  (ML_bot_iff_of_equiv (cylinderField k)).mp (ML_cylinder_bot (ML_A₁ k))

theorem A₂_cylinder_DK : DK k (Polynomial (A₂ k)) = ⊤ :=
  (DK_top_iff_of_equiv (cylinderField k)).mp (A₁_cylinder_DK k)

/-- The same two invariant values as for affine three-space, with a genuine
factorization obstruction. This rules out an inference from these two values
alone and makes no assertion about cancellation from affine four-space. -/
theorem cylinder_countermodel :
    ML k (A₂ k) ≠ ⊥ ∧ ML k (Polynomial (A₂ k)) = ⊥ ∧ DK k (Polynomial (A₂ k)) = ⊤ ∧
      ¬ Nonempty (Polynomial (A₂ k) ≃ₐ[k] MvPolynomial (Fin 3) k) :=
  ⟨ML_A₂_nonconstant k, A₂_cylinder_ML k, A₂_cylinder_DK k,
    fun ⟨e⟩ => (A₂_cylinder_not_polynomial k _).false e⟩

end ZariskiCancellationCharZeroDimThree.Danielewski
