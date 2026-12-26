import CondensedApex.IntegerShift
import CondensedApex.BoundedCharacters
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Adelic
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
open CategoryTheory.Abelian
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
attribute [local instance] HasDerivedCategory.standard copies_limits copies_colimits power_add
local notation "U" => D₀ ProdZ
local notation "H" => ProfiniteIntegers
variable {X Y : A} {w : ℕ → ℕ}
open CondensedFrontier.Tensor CondensedApex.Corona
local notation "R" => D₀ (disc ℚ)

def first_integer :
    Ext.{0} integers (disc ℤ) 1 ≃+ boundedSequence RatModInt :=
  ((integer_shift 0).symm.trans Ext.addEquiv₀).trans (characters RatModInt)

def first_cohomology :
    (homologyFunctor AddCommGrpCat.{1} (1:ℤ)).obj (derivedHom integers (disc ℤ)) ≃+
      boundedSequence RatModInt :=
  (derivedHomExt integers (disc ℤ) 1).trans first_integer

theorem rational_derived : IsZero (derivedHom integers (disc ℚ)) :=
  rational_vanish.vanishes

end CondensedApex.Adelic
