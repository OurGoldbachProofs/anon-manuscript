import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Central

/-!
Finite representations of a simple algebra. The same simple left ideal controls both
a representation and the regular module, so multiplicity can be eliminated from the
dimension of the commutant.
-/

open Module MulOpposite

variable {F R M : Type*} [Field F] [Ring R] [Algebra F R] [AddCommGroup M] [Module F M]

lemma actionTower (ρ : R →ₐ[F] End F M) :
    let _ := Module.compHom M ρ.toRingHom
    IsScalarTower F R M := by
  let _ := Module.compHom M ρ.toRingHom
  refine IsScalarTower.of_algebraMap_smul (fun a x => ?_)
  change ρ (algebraMap F R a) x = _
  rw [ρ.commutes]
  rfl

section
variable [IsSimpleRing R] [FiniteDimensional F R] [FiniteDimensional F M]

lemma normalForm (ρ : R →ₐ[F] End F M) (I : Ideal R) [IsSimpleModule R I] :
    ∃ (n : ℕ) (e : M ≃ₗ[F] (Fin n → I)), ∀ r x, e (ρ r x) = r • e x := by
  let _ := Module.compHom M ρ.toRingHom
  let _ := actionTower ρ
  let _ := IsArtinianRing.of_finite F R
  let _ := Module.Finite.of_restrictScalars_finite F R M
  obtain ⟨n, ⟨e⟩⟩ := ((IsSimpleRing.isIsotypic R R).isIsotypicOfType M I).linearEquiv_fun
  refine ⟨n, e.restrictScalars F, fun r x => ?_⟩
  exact e.map_smul r x

/-- Equal-dimensional representations on a fixed vector space are intertwined by an
invertible linear map, including when their common source is not central. -/
theorem intertwine (ρ σ : R →ₐ[F] End F M) :
    ∃ e : M ≃ₗ[F] M, ∀ r x, e (ρ r x) = σ r (e x) := by
  let _ := IsArtinianRing.of_finite F R
  obtain ⟨_, _, I, hI, _⟩ := (IsSimpleRing.isIsotypic R R).linearEquiv_fun
  obtain ⟨n, e, he⟩ := normalForm ρ I
  obtain ⟨m, f, hf⟩ := normalForm σ I
  have : Nontrivial I := IsSimpleModule.nontrivial R I
  have hn : n = m := by
    have h := e.finrank_eq.symm.trans f.finrank_eq
    simp only [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h
    exact Nat.eq_of_mul_eq_mul_right finrank_pos h
  subst m
  refine ⟨e.trans f.symm, fun r x => ?_⟩
  apply f.injective
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hf, he]

end

section
variable (F R M) [IsSimpleRing R] [FiniteDimensional F R] [FiniteDimensional F M]
  [Module R M] [IsScalarTower F R M] [Nontrivial M]

/-- Dimension and simplicity of the endomorphism algebra of a nonzero module. -/
theorem endStructure :
    IsSimpleRing (End R M) ∧ finrank F R * finrank F (End R M) = finrank F M ^ 2 := by
  classical
  let _ := IsArtinianRing.of_finite F R
  let _ := Module.Finite.of_restrictScalars_finite F R M
  obtain ⟨n, hn, I, hI, ⟨e⟩⟩ := (IsSimpleRing.isIsotypic R R).linearEquiv_fun
  obtain ⟨m, ⟨f⟩⟩ := ((IsSimpleRing.isIsotypic R R).isIsotypicOfType M I).linearEquiv_fun
  let g := (e.conjAlgEquiv F).trans (endVecAlgEquivMatrixEnd (Fin n) F R I)
  let h := (f.conjAlgEquiv F).trans (endVecAlgEquivMatrixEnd (Fin m) F R I)
  have dr : finrank F R = n * finrank F I := by
    simpa [finrank_pi_fintype] using (e.restrictScalars F).finrank_eq
  have dm : finrank F M = m * finrank F I := by
    simpa [finrank_pi_fintype] using (f.restrictScalars F).finrank_eq
  have de : finrank F R = n * n * finrank F (End R I) := by
    have u := ((opLinearEquiv F (M := R)).trans
      ((AlgEquiv.moduleEndSelf F).trans g).toLinearEquiv).finrank_eq
    simpa [finrank_matrix] using u
  have dh : finrank F (End R M) = m * m * finrank F (End R I) := by
    simpa [finrank_matrix] using h.toLinearEquiv.finrank_eq
  constructor
  · have : NeZero m := ⟨fun hm => finrank_pos.ne' (dm.trans (by rw [hm, zero_mul]))⟩
    exact IsSimpleRing.of_ringEquiv h.symm.toRingEquiv inferInstance
  · apply Nat.eq_of_mul_eq_mul_right (show 0 < n * n from Nat.mul_pos
      (NeZero.pos n) (NeZero.pos n))
    calc
      _ = finrank F R * (n * n * finrank F (End R I)) * m ^ 2 := by rw [dh]; ring
      _ = _ := by rw [← de, dr, dm]; ring

end

end Central
end CentralSimpleAlgebrasAndCubics
