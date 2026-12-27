import SerreUniformitySiegelAndNonSplitCartan.SusCFibers
import SerreUniformitySiegelAndNonSplitCartan.SusSLagrangian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

open Matrix Symplectic
variable {K : Type} [Field K]

abbrev Coordinates (K : Type) := Fin 2 → K

def weil : LinearMap.BilinForm K (Coordinates K) :=
  LinearMap.mk₂ K (fun x y => x 0 * y 1 - x 1 * y 0)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

theorem weilPerfect : (weil (K := K)).Nondegenerate := by
  constructor <;> intro x h <;> funext i <;> fin_cases i
  · simpa [weil] using h ![0,1]
  · simpa [weil] using h ![1,0]
  · simpa [weil] using h ![0,1]
  · simpa [weil] using h ![1,0]

noncomputable def matrixAction (a : GL (Fin 2) K) : Coordinates K ≃ₗ[K] Coordinates K :=
  LinearMap.GeneralLinearGroup.toLinearEquiv (GeneralLinearGroup.toLin a)

theorem weilDet (a : GL (Fin 2) K) (x y : Coordinates K) :
    weil (matrixAction a x) (matrixAction a y) =
      (GeneralLinearGroup.det a).val * weil x y := by
  change weil (a.val *ᵥ x) (a.val *ᵥ y) = a.val.det * weil x y
  simp [weil, det_fin_two]
  ring

noncomputable def graphOf (a : GL (Fin 2) K) :=
  (matrixAction a).toLinearMap.graph

theorem exactGraph (a : GL (Fin 2) K) (ha : GeneralLinearGroup.det a = -1)
    (z : Coordinates K × Coordinates K) :
    (∀ y ∈ graphOf a, productForm weil weil 1 1 z y = 0) ↔ z ∈ graphOf a := by
  have h : balanced weil weil 1 1 (matrixAction a).toLinearMap := by
    apply balanceOfMultiplier (c := (GeneralLinearGroup.det a).val) (weilDet a)
    simp [ha]
  exact graphOrthogonal h weilPerfect isUnit_one z

theorem graphOfInjective : Function.Injective (@graphOf K _) := by
  intro a b h
  have e := graphInjective h
  apply GeneralLinearGroup.toLin.injective
  exact Units.ext e

theorem stableUnderCartan {u : K} {a g : GL (Fin 2) K}
    (ha : a ∈ Cartan.torus u) (hg : g ∈ Cartan.torus u) :
    ∀ z ∈ graphOf a, (matrixAction g z.1, matrixAction g z.2) ∈ graphOf a := by
  apply (graphStable _ _ _).mpr
  intro x
  change g.val *ᵥ a.val *ᵥ x = a.val *ᵥ g.val *ᵥ x
  rw [mulVec_mulVec, mulVec_mulVec]
  have h : g.val * a.val = a.val * g.val := congrArg Units.val (Cartan.torus_commute hg ha)
  rw [h]

theorem stableGraphCard [Finite K] (u : K) [Fact (¬ IsSquare u)] :
    Nat.card (Set.range fun a : {z : Cartan.torus u // Cartan.restrictedDet u z = -1} =>
      graphOf a.val.val) = Nat.card K + 1 := by
  have hi : Function.Injective (fun a : {z : Cartan.torus u // Cartan.restrictedDet u z = -1} =>
      graphOf a.val.val) := fun _ _ h => Subtype.ext (Subtype.ext (graphOfInjective h))
  rw [← Nat.card_congr (Equiv.ofInjective _ hi)]
  exact Cartan.anti_order u

end SerreUniformitySiegelAndNonSplitCartan
