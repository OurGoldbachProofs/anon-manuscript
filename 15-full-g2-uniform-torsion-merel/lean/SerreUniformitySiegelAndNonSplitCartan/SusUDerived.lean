import SerreUniformitySiegelAndNonSplitCartan.SusUGauss
import SerreUniformitySiegelAndNonSplitCartan.SusUStepReduction
import SerreUniformitySiegelAndNonSplitCartan.SusUDepth

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan
open Matrix
open scoped commutatorElement

/-- Every special-linear element at doubled depth belongs to each multiplicatively closed
predicate containing commutators of principal-neighbourhood elements. The factorization uses
three commutators and does not divide by two. -/
theorem tripleCommutator {p : ℕ} [Fact p.Prime] {e : ℕ} (he : 0 < e)
    (P : GL (Fin 2) (PadicInt p) → Prop) (hm : ∀ a b, P a → P b → P (a * b))
    (hc : ∀ a b : GL (Fin 2) (PadicInt p), GeneralLinearGroup.map (PadicInt.toZModPow e) a = 1 →
      GeneralLinearGroup.map (PadicInt.toZModPow e) b = 1 → P ⁅a,b⁆)
    (g : GL (Fin 2) (PadicInt p)) (hg : GeneralLinearGroup.det g = 1)
    (hr : GeneralLinearGroup.map (PadicInt.toZModPow (2 * e)) g = 1) : P g := by
  have hred := (GeneralLinearGroup.ext_iff _ _).mp hr
  have h01 := hred 0 1
  have h10 := hred 1 0
  have h11 := hred 1 1
  simp only [GeneralLinearGroup.map_apply, Units.val_one, Matrix.one_apply, zero_ne_one,
    one_ne_zero, ↓reduceIte] at h01 h10 h11
  obtain ⟨x, hx⟩ := offDiagonalAtDouble h01
  obtain ⟨y, hy⟩ := offDiagonalAtDouble h10
  obtain ⟨z, hz⟩ := diagonalAtDouble h11
  let r := (p : PadicInt p) ^ e
  have hr₀ : PadicInt.toZModPow e r = 0 := pLevelZero p e
  have hu : IsUnit (1 + r) := by simpa [r] using onePlusLevelUnit he (1 : PadicInt p)
  have hd : IsUnit (1 + r ^ 2 * z) := by
    rw [sq, mul_assoc]
    exact onePlusLevelUnit he (r * z)
  obtain ⟨a, b, hab⟩ := pivotFactor hg r x y z hx hy hz hd
  rw [hab, ← upperStepComm r a hu, ← lowerStepComm r b hu]
  refine hm _ _ (hm _ _ ?_ ?_) ?_
  · exact hc _ _ (scaleFirstReduces _ hr₀ hu) (upperStepReduces _ hr₀ a)
  · exact hc _ _ (by simpa using upperStepReduces _ hr₀ 1) (lowerStepReduces _ hr₀ (-z))
  · exact hc _ _ (scaleLastReduces _ hr₀ hu) (lowerStepReduces _ hr₀ b)

theorem doubleDepthDerived {p : ℕ} [Fact p.Prime] {e : ℕ} (he : 0 < e)
    (g : GL (Fin 2) (PadicInt p)) (hg : GeneralLinearGroup.det g = 1)
    (hr : GeneralLinearGroup.map (PadicInt.toZModPow (2 * e)) g = 1) :
    let U : Subgroup (GL (Fin 2) (PadicInt p)) :=
      (GeneralLinearGroup.map (PadicInt.toZModPow e)).ker
    g ∈ ⁅U,U⁆ := by
  intro U
  apply tripleCommutator he (fun x => x ∈ ⁅U,U⁆) _ _ g hg hr
  · exact fun _ _ ha hb => Subgroup.mul_mem _ ha hb
  · exact fun _ _ ha hb => Subgroup.commutator_mem_commutator
      (MonoidHom.mem_ker.mpr ha) (MonoidHom.mem_ker.mpr hb)

end SerreUniformitySiegelAndNonSplitCartan
