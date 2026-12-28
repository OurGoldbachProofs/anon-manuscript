import ZariskiCancellationCharZeroDimThree.ZczACubicSection
import ZariskiCancellationCharZeroDimThree.ZczACubicJet

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k σ : Type*} [Field k]

/-- A simultaneous coordinatewise affine change. -/
noncomputable def aeh_unscale (a b : k) (ha : a ≠ 0) :
    MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k := by
  let f : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
    MvPolynomial.aeval (fun i => MvPolynomial.C a⁻¹ * (MvPolynomial.X i - MvPolynomial.C b))
  let g : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
    MvPolynomial.aeval (fun i => MvPolynomial.C a * MvPolynomial.X i + MvPolynomial.C b)
  refine AlgEquiv.ofAlgHom f g (MvPolynomial.algHom_ext ?_) (MvPolynomial.algHom_ext ?_)
  · intro i
    simp only [f, g, AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, AlgHom.id_apply]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul, sub_add_cancel]
  · intro i
    simp only [f, g, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sub, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, AlgHom.id_apply]
    rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]

theorem aeh_unscale_apply (a b : k) (ha : a ≠ 0) (i : σ) :
    aeh_unscale a b ha (MvPolynomial.C a * MvPolynomial.X i + MvPolynomial.C b) =
      MvPolynomial.X i := by
  change MvPolynomial.aeval
    (fun j => MvPolynomial.C a⁻¹ * (MvPolynomial.X j - MvPolynomial.C b)) _ = _
  simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    MvPolynomial.algebraMap_eq]
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul, sub_add_cancel]

/-- In every affine presentation of the cylinder, x requires at least two variables. -/
theorem aeh_cubic_no_unary {K : Type} [Field K] [CharZero K]
    (e : Cubic.A K ≃ₐ[K] MvPolynomial σ K) (i : σ) (p : Polynomial K) :
    e (Cubic.x K) ≠ Polynomial.aeval (MvPolynomial.X i) p := by
  intro h
  let g := (aeh_cubicSection K).comp e.symm.toAlgHom
  have hg : g (e (Cubic.x K)) = Polynomial.X := by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply, aeh_cubicSection_x]
  obtain ⟨a, ha, b, rfl⟩ := aeh_section_linear g _ hg h
  rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
    MvPolynomial.algebraMap_eq] at h
  apply aeh_cubic_no_coordinate (e.trans (aeh_unscale a b ha)) i
  rw [AlgEquiv.trans_apply, h, aeh_unscale_apply]

end ZariskiCancellationCharZeroDimThree
