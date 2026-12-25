import CondensedDeepExt.TensorRational
import CondensedDeepExt.CrtTensor
import CondensedDeepExt.CrtPrime

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory CategoryTheory.Pretriangulated
open DerivedCondensed.Light SolidDerivedAPI
open LiquidNullSequence CondensedDeep
namespace CondensedDeepExt.Solid
local notation "A" => LightCondAb
local notation "D" => DerivedCategory A
local notation "Z" => (𝟙_ LightCondAb)
variable [HasDerivedCategory LightCondAb]

variable {p q : ℕ}

lemma local_kill (hp : 2 ≤ p) :
    IsZero (D₀ (LocalField p) ⊗ D₀ (CondensedDeep.Circle (fixedBase p))) := by
  have z : IsZero (D₀ (CondensedDeep.Circle (fixedBase p)) ⊗ D₀ (disc (Primary p))) :=
    (covanish _ (local_base_exact p)).mpr (loc_tensor_invert hp _
      (scalar_map (local_circle_mul_iso p)))
  exact (adic_zero hp).of_iso
    ((β_ _ _) ≪≫ (killThird _ (local_exact_h p) z).symm ≪≫ (β_ _ _))

def invertPrime (hp : 2 ≤ p) :
    D₀ (Adic p) ⊗ D₀ (disc (Loc p)) ≅ D₀ (LocalField p) :=
  killThird _ (local_exact_l hp) (adic_zero hp) ≪≫ β_ _ _ ≪≫
    (killThird _ (diagonal_sequence (w := fixedBase p) (fun _ => hp)) (local_kill hp)).symm ≪≫
    cancelUnit _

def rationalInvert (hp : 2 ≤ p) :
    D₀ (disc (Loc p)) ⊗ D₀ (disc ℚ) ≅ D₀ (disc ℚ) :=
  have := loc_tensor_invert hp (D₀ (disc ℚ))
    (scalar_map (rational_mul_iso p (by omega)))
  β_ _ _ ≪≫ (asIso (D₀ (disc ℚ) ◁ fromHeart.map (localUnit p))).symm ≪≫ cancelUnit _

def adicRational (hp : Nat.Prime p) :
    D₀ (Adic p) ⊗ D₀ (disc ℚ) ≅ D₀ (LocalField p) :=
  (Iso.refl _ ⊗ᵢ (rationalInvert hp.two_le).symm) ≪≫ (α_ _ _ _).symm ≪≫
    (invertPrime hp.two_le ⊗ᵢ Iso.refl _) ≪≫
      scalarCancel _ (fun _ hn => scalar_map (local_scalar_iso hp hn))

lemma disjoint_tensor {X Y : DSolid} (h : IsZero (X ⊗ Y)) (W : DSolid) :
    IsZero ((X ⊗ W) ⊗ Y) :=
  ((tensorRight W).map_isZero h).of_iso
    ((α_ X W Y) ≪≫ (Iso.refl X ⊗ᵢ β_ W Y) ≪≫ (α_ X Y W).symm)

theorem localDisjoint (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) :
    IsZero (D₀ (LocalField p) ⊗ D₀ (LocalField q)) := by
  have z := disjoint_tensor (distinctPrimes hp hq h) (D₀ (disc ℚ))
  exact ((tensorRight (D₀ (disc ℚ))).map_isZero z).of_iso
    (((adicRational hp).symm ⊗ᵢ (adicRational hq).symm) ≪≫ (α_ _ _ _).symm)

end CondensedDeepExt.Solid
