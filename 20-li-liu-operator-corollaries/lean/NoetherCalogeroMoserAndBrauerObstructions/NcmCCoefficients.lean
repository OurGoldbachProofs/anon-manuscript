import NoetherCalogeroMoserAndBrauerObstructions.NcmCAction
import Mathlib.Algebra.MvPolynomial.Equiv

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

noncomputable section

open IntermediateField

variable (L : Type*) [Field L] [Algebra ℚ L]

def coeffAct (τ : L ≃ₐ[ℚ] L) : RationalField L 8 ≃ₐ[ℚ] RationalField L 8 :=
  IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.mapAlgEquiv (Fin 8) τ)

theorem coeffAct_poly (τ : L ≃ₐ[ℚ] L) (p : MvPolynomial (Fin 8) L) :
    coeffAct L τ (algebraMap _ (RationalField L 8) p) =
      algebraMap _ (RationalField L 8) (MvPolynomial.map τ.toRingEquiv.toRingHom p) := by
  rw [coeffAct, IsFractionRing.algEquivOfAlgEquiv_algebraMap, MvPolynomial.mapAlgEquiv_apply]
  rfl

theorem coeffAct_coordinate (τ : L ≃ₐ[ℚ] L) (i : Fin 8) :
    coeffAct L τ (coordinate L 8 i) = coordinate L 8 i := by
  rw [coordinate, coeffAct_poly, MvPolynomial.map_X]

theorem coeffAct_scalar (τ : L ≃ₐ[ℚ] L) (a : L) :
    coeffAct L τ (algebraMap L (RationalField L 8) a) = algebraMap L (RationalField L 8) (τ a) := by
  rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 8) L) (RationalField L 8), coeffAct_poly]
  change algebraMap _ (RationalField L 8)
    (MvPolynomial.map τ.toRingEquiv.toRingHom (MvPolynomial.C a)) = _
  rw [MvPolynomial.map_C, IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 8) L)
    (RationalField L 8) (τ a)]
  rfl

theorem coeffAct_mul (σ τ : L ≃ₐ[ℚ] L) (x : RationalField L 8) :
    coeffAct L (σ * τ) x = coeffAct L σ (coeffAct L τ x) := by
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 8) L) x
  simp only [map_div₀, coeffAct_poly, MvPolynomial.map_map]
  rfl

theorem coeffAct_one (x : RationalField L 8) : coeffAct L 1 x = x := by
  exact (coeffAct L 1).injective (by rw [← coeffAct_mul, one_mul])

end

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
