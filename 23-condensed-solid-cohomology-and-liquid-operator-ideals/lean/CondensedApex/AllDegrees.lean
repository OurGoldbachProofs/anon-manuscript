import CondensedApex.AdelicStages
import CondensedApex.VectorTest
import CondensedApex.DerivedQuotient
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Computed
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
open CondensedApex.Cohomology
local notation "D" => disc RatModInt
variable {p : ℕ}

open CondensedApex.IntegralCover CondensedApex.Adelic

def higher_integer (n : ℕ) :
    Ext.{0} integers (disc ℤ) (n+2) ≃+ Cohomology.classes productStages D n :=
  (integer_shift (n+1)).symm.trans
    ((extSourceIso D nullProduct (n+1)).trans
      (at_union _ productCover product_union stages_free n))

def higher_corona (hp : 2 ≤ p) (n : ℕ) :
    Ext.{0} (corona p) (LocalField p) (n+2) ≃+
      Cohomology.classes (Scale.stages hp) (LocalField p) n :=
  (Field.shift_high hp n).symm.trans
    (at_union _ (Scale.cone hp) (Scale.union hp) (fun _ => Field.series_field_high hp) n)

def higher_vector (hp : 2 ≤ p) (n : ℕ) :
    Ext.{0} (rational p) (LocalField p) (n+1) ≃
      Cohomology.classes (Scale.stages hp) (LocalField p) n :=
  (Field.vector_ext hp (n+1)).trans
    (at_union _ (Scale.cone hp) (Scale.union hp) (fun _ => Field.series_field_high hp) n).toEquiv

def higher_probe (hp : 2 ≤ p) (n : ℕ) :
    (U ⟶ (Vector.object p)⟦((n+1:ℕ):ℤ)⟧) ≃
      Cohomology.classes (Scale.stages hp) (rational p) n :=
  (Vector.probe hp (n+1)).trans
    (at_union _ (Scale.cone hp) (Scale.union hp) (fun _ => powers_free hp) n).toEquiv

def zero_probe (hp : 2 ≤ p) :
    (U ⟶ Vector.object p) ≃ (integral p ⟶ rational p) :=
  let e := (shiftFunctorZero DSolid ℤ).app (Vector.object p)
  ((Iso.refl U).homCongr e.symm).trans ((Vector.probe hp 0).trans Ext.addEquiv₀.toEquiv)

theorem negative_probe (hp : 2 ≤ p) (n : ℤ) (hn : n < 0) :
    Subsingleton (U ⟶ (Vector.object p)⟦n⟧) := by
  let e := Vector.underlying hp
  let X := D₀ (integral p)
  let Y := D₀ (rational p)
  let V := Vector.object p
  let a := (ρ_ U).symm.homCongr (Iso.refl (V⟦n⟧))
  let b := (solidAdjunction U).homEquiv (𝟙_ DSolid) (V⟦n⟧)
  let c := outputShift U V n ≪≫ (shiftFunctor DSolid n).mapIso e ≪≫ (outputShift X Y n).symm
  let d := ((a.trans b).trans ((Iso.refl _).homCongr c)).trans
    ((solidAdjunction X).homEquiv _ _).symm
  let t := (ρ_ X).homCongr (Iso.refl (Y⟦n⟧))
  let v := ((d.trans t).trans (back n X Y).symm).trans
    (((shiftFunctor DSolid (-n)).mapIso (reflectIso _ (integral_solid hp))).homCongr
      (reflectIso _ (rational_solid hp)))
  have := no_maps (integral_solid hp) (rational_solid hp) n (fun _ hn' => by omega)
  exact v.injective.subsingleton

end CondensedApex.Computed
