import CondensedFrontier.SquareMap
import CondensedFrontier.SquareOff

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory DerivedCategory
open DerivedCondensed.Light SolidDerivedAPI NullSequenceAPI
open LiquidNullSequence CondensedDeep CondensedDeepExt CondensedDeepExt.Solid
namespace CondensedFrontier.Tensor
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
variable [HasDerivedCategory LightCondAb]

variable {p : ℕ}

/-- Grid coordinates are enumerated by Nat.pair, as in encode_proj. -/
def integral_square (hp : Nat.Prime p) :
    D₀ (integral p) ⊗ D₀ (integral p) ≅ D₀ (integral p) :=
  atHeart _ (integral_solid hp.two_le) (square_off hp) (square_zero hp)

def square_heart (hp : Nat.Prime p) :
    C (integral p) (integral_solid hp.two_le) ⊗ C (integral p) (integral_solid hp.two_le) ≅
      C (integral p) (integral_solid hp.two_le) :=
  asHeart _ _ _ (integral_square hp)

def mixed_square (hp : Nat.Prime p) :
    D₀ (integral p) ⊗ D₀ (rational p) ≅ D₀ (rational p) :=
  (Iso.refl _ ⊗ᵢ (invert_integral hp.two_le).symm) ≪≫ (α_ _ _ _).symm ≪≫
    (integral_square hp ⊗ᵢ Iso.refl _) ≪≫ invert_integral hp.two_le

def rational_square (hp : Nat.Prime p) :
    D₀ (rational p) ⊗ D₀ (rational p) ≅ D₀ (rational p) :=
  have : IsIso (p • 𝟙 (rational p)) := functor_scalar Null _ (local_mul_iso hp.two_le)
  have := loc_tensor_invert hp.two_le _ (scalar_map this)
  (Iso.refl _ ⊗ᵢ (invert_integral hp.two_le).symm) ≪≫ (α_ _ _ _).symm ≪≫
    ((β_ _ _ ≪≫ mixed_square hp) ⊗ᵢ Iso.refl _) ≪≫
    (asIso (D₀ (rational p) ◁ fromHeart.map (localUnit p))).symm ≪≫ cancelUnit _

end CondensedFrontier.Tensor
