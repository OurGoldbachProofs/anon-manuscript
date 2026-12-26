import CondensedApex.IntegerValue
import CondensedApex.GlobalStages
import CondensedApex.AcyclicCover
import CondensedApex.CoronaDual
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.IntegralCover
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
open CondensedApex.Cohomology CondensedApex.Adelic
local notation "D" => disc RatModInt
variable {p : ℕ}

def exchange_power (hx : IsLightSolid X) (hy : IsLightSolid Y) (n : ℕ)
    (hB : IsLightSolid (productSpace X)) (e : D₀ X ⊗ U ≅ D₀ (productSpace X)) :
    Ext.{0} (productSpace X) Y n ≃ Ext.{0} X (cZero Y) n :=
  let a := changeInput (e.symm ≪≫ β_ _ _) (D₀ Y) ≪≫ reassocDual _ _ _ ≪≫
    (ihom (D₀ X)).mapIso (dualPower _ ≪≫ nullHeart hy)
  ((Field.compare hB hy n).trans
    ((Iso.refl _).homCongr ((shiftFunctor DSolid (n:ℤ)).mapIso a))).trans
    (Field.compare hx (isLightSolid_ihom _ _ hy) n).symm

lemma discrete_orders : FreeOfHigher H (cZero D) := by
  have h : NullExt H (cZero (disc ℚ)) := by
    intro i
    have := discrete_orthogonal i
    exact (extTargetIso H (@asIso _ _ _ _ _ (finite_iso ℚ)).symm i).toEquiv.subsingleton
  intro n
  let e := connectExt (ratMod_exact.map_of_exact Null) h (n+1)
  let b := (@asIso _ _ _ _ _ (finite_iso ℤ)).symm
  have := presented_ext_high (radix_mono factorial_lower) (disc_solid (Terms ℤ)) n
  exact (e.trans (extTargetIso H b _)).toEquiv.subsingleton

theorem stages_free :
    ∀ i, FreeOfHigher (productStages.obj i) D := by
  intro i n
  have := discrete_orders n
  let h := completion_solid factorial_lower
  let a := exchange_power h (disc_solid RatModInt) (n+1) (isLightSolid_pi_nat _ fun _ => h)
    (presentedPower (radix_mono factorial_lower) h)
  exact ((extSourceIso D stageProduct.symm (n+1)).toEquiv.trans a).injective.subsingleton

theorem powers_free (hp : 2 ≤ p) : FreeOfHigher (series p) (rational p) := by
  intro n
  let k := D₀ (LocalField p)
  let u := D₀ ProdZ
  let v := D₀ (rational p)
  let a : (ihom u).obj k ≅ v := dualPower _ ≪≫ nullHeart (field_solid p hp)
  let e := (ihom (D₀ (series p))).mapIso a.symm ≪≫ dualMixed _ _ k ≪≫
    (ihom u).mapIso (Field.series_field hp) ≪≫ dualPower v ≪≫ nullHeart (rational_solid hp)
  have := integerExt (cZero (rational p)) n
  exact (Field.identify (series_solid hp) (rational_solid hp)
    (isLightSolid_ihom _ _ (rational_solid hp)) e (n+1)).injective.subsingleton

end CondensedApex.IntegralCover
