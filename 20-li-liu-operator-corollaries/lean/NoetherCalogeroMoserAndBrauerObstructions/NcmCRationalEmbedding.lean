import NoetherCalogeroMoserAndBrauerObstructions.NcmCCoefficients

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

noncomputable section

open IntermediateField

variable (L : Type*) [Field L] [Algebra ℚ L]

open MvPolynomial

def rationalPolynomial : MvPolynomial (Fin 8) ℚ →ₐ[ℚ] RationalField L 8 :=
  (IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 8) L) (RationalField L 8)).comp
    (mapAlgHom (Algebra.ofId ℚ L))

theorem rationalPolynomial_apply (p : MvPolynomial (Fin 8) ℚ) :
    rationalPolynomial L p = algebraMap _ (RationalField L 8)
      (MvPolynomial.map (algebraMap ℚ L) p) := rfl

theorem rationalPolynomial_injective : Function.Injective (rationalPolynomial L) :=
  (IsFractionRing.injective (MvPolynomial (Fin 8) L) (RationalField L 8)).comp
    (MvPolynomial.map_injective (algebraMap ℚ L) (algebraMap ℚ L).injective)

def rationalEmbedding : RationalField ℚ 8 →ₐ[ℚ] RationalField L 8 :=
  IsFractionRing.liftAlgHom (rationalPolynomial_injective L)

theorem rationalEmbedding_poly (p : MvPolynomial (Fin 8) ℚ) :
    rationalEmbedding L (algebraMap _ (RationalField ℚ 8) p) =
    algebraMap _ (RationalField L 8) (MvPolynomial.map (algebraMap ℚ L) p) := by
  rw [rationalEmbedding, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl

theorem rationalEmbedding_coordinate (i : Fin 8) :
    rationalEmbedding L (coordinate ℚ 8 i) = coordinate L 8 i := by
  rw [coordinate, rationalEmbedding_poly, map_X]
  rfl

theorem fixedRational (τ : L ≃ₐ[ℚ] L) (v : RationalField ℚ 8) :
    coeffAct L τ (rationalEmbedding L v) = rationalEmbedding L v := by
  have he : τ.toRingEquiv.toRingHom.comp (algebraMap ℚ L) = algebraMap ℚ L :=
    RingHom.ext (fun a => τ.commutes a)
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 8) ℚ) v
  simp only [map_div₀, rationalEmbedding_poly, coeffAct_poly, MvPolynomial.map_map, he]

end

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
