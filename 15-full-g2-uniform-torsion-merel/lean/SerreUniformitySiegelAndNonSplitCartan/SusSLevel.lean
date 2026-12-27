import SerreUniformitySiegelAndNonSplitCartan.SusSPlane
import SerreUniformitySiegelAndNonSplitCartan.SusSProduct

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Symplectic
variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]

def normalizeLevel (u : Rˣ) : (R × R) ≃ₗ[R] (R × R) where
  toFun x := (x.1, (↑u⁻¹ : R) * x.2)
  invFun x := (x.1, (↑u : R) * x.2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' := by intros; ext <;> simp [mul_add]
  map_smul' := by intros; ext <;> simp; ring

theorem normalizeLevelPair (u : Rˣ) (x y : R × R) :
    ↑u * plane (normalizeLevel u x) (normalizeLevel u y) = plane x y := by
  change ↑u * (x.1 * (↑u⁻¹ * y.2) - (↑u⁻¹ * x.2) * y.1) = x.1 * y.2 - x.2 * y.1
  calc
    _ = ((↑u : R) * ↑u⁻¹) * (x.1 * y.2 - x.2 * y.1) := by ring
    _ = _ := by simp

/-- Normalize the polarization multiplier on each plane of a coprime level. -/
theorem correctedLevel (C : LinearMap.BilinForm R W)
    (q : ((R × R) × (R × R)) ≃ₗ[R] W) {n : R} (hn : IsUnit n)
    (hq : ∀ x y, C (q x) (q y) = n * productForm plane plane 1 1 x y) :
    ∃ s : ((R × R) × (R × R)) ≃ₗ[R] W,
      ∀ x y, C (s x) (s y) = productForm plane plane 1 1 x y := by
  obtain ⟨u, rfl⟩ := hn
  refine ⟨((normalizeLevel u).prodCongr (normalizeLevel u)).trans q, ?_⟩
  intro x y
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hq]
  simp only [productForm, LinearMap.mk₂_apply, one_mul, LinearEquiv.prodCongr_apply,
    mul_add, normalizeLevelPair]

theorem correctedCoprime {m n : ℕ} (h : n.Coprime m) [Module (ZMod m) W]
    (C : LinearMap.BilinForm (ZMod m) W)
    (q : ((ZMod m × ZMod m) × (ZMod m × ZMod m)) ≃ₗ[ZMod m] W)
    (hq : ∀ x y, C (q x) (q y) = n * productForm plane plane 1 1 x y) :
    ∃ s : ((ZMod m × ZMod m) × (ZMod m × ZMod m)) ≃ₗ[ZMod m] W,
      ∀ x y, C (s x) (s y) = productForm plane plane 1 1 x y :=
  correctedLevel C q ((ZMod.isUnit_iff_coprime n m).mpr h) hq

end SerreUniformitySiegelAndNonSplitCartan.Symplectic
