import CondensedApex.FactorialBound
import CondensedApex.DualExt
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

def rational_power : (ihom U).obj R ≅ C (disc (Terms ℚ)) (disc_solid _) :=
  dualPower R ≪≫ nullHeart (disc_solid ℚ) ≪≫
    (fromHeart.mapIso (@asIso _ _ _ _ _ (finite_iso ℚ))).symm ≪≫ reflectIso _ _

theorem profinite_to_rationals : IsZero ((ihom (D₀ H)).obj R) := by
  apply generated
  intro n
  let _ := (solidLeft (D₀ H)).shift
  let _ := (solidLeft U).shift
  let a : D₀ H ⊗ U⟦-n⟧ ≅ U ⊗ (C H (completion_solid factorial_lower))⟦-n⟧ :=
    ((tensorLeft (D₀ H)).commShiftIso (-n)).app U ≪≫
      (shiftFunctor DSolid (-n)).mapIso ((β_ _ _) ≪≫
        (Iso.refl _ ⊗ᵢ reflectIso _ (completion_solid factorial_lower))) ≪≫
      (((tensorLeft U).commShiftIso (-n)).app _).symm
  let b := ((back n U ((ihom (D₀ H)).obj R)).symm.trans
    ((solidAdjunction (D₀ H)).homEquiv _ _).symm).trans (a.homCongr (Iso.refl R))
  let e := (b.trans ((solidAdjunction U).homEquiv _ _)).trans
    ((Iso.refl _).homCongr rational_power)
  have := no_maps (completion_solid factorial_lower) (disc_solid (Terms ℚ)) n
    (fun m _ => discrete_orthogonal m)
  exact e.injective.subsingleton

def global_absorb : D₀ integers ⊗ D₀ H ≅ D₀ integers :=
  let h := factorial_zero factorial_lower
  let v := (covanish _ (diagonal_sequence factorial_lower)).mp h
  absorbsH _ (perpendicular (completion_solid factorial_lower) _ v h)

theorem integers_to_rationals : IsZero ((ihom (D₀ integers)).obj R) := by
  let e := changeInput (global_absorb.symm ≪≫ β_ _ _) R ≪≫
    reassocDual _ _ _
  have z := profinite_to_rationals
  have h : IsZero ((ihom (D₀ integers)).obj ((ihom (D₀ H)).obj R)) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply ((solidAdjunction (D₀ integers)).homEquiv _ _).symm.injective
    exact z.eq_of_tgt _ _
  exact h.of_iso e

theorem rational_vanish : NullExt integers (disc ℚ) := by
  intro n
  let e := Field.compare (X := integers) (isLightSolid_ihom _ _ (completion_solid factorial_lower))
    (disc_solid ℚ) n
  have h := (shiftFunctor DSolid (n:ℤ)).map_isZero integers_to_rationals
  exact ⟨fun _ _ => e.injective (h.eq_of_tgt _ _)⟩

def integer_shift (n : ℕ) :
    Ext.{0} integers (disc RatModInt) n ≃+ Ext.{0} integers (disc ℤ) (n+1) :=
  connectExt ratMod_exact rational_vanish n

end CondensedApex.Adelic
