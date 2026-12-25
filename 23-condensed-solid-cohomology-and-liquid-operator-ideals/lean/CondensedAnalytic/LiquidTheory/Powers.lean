import CondensedAnalytic.LiquidTheory.SmashTensor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! Arbitrary countable powers, including the empty power. In the infinite
case the enumeration is chosen explicitly up to Denumerable.eqv. -/
noncomputable section
open CategoryTheory Limits MonoidalCategory
open DerivedCondensed.Examples DerivedCondensed.Light

namespace CondensedAnalytic.LiquidTheory

abbrev zPower (I : Type) : LightCondAb := ∏ᶜ (fun _ : I => 𝟙_ LightCondAb)

theorem power_solid (I : Type) : IsLightSolid (zPower I) :=
  isLightSolid_limit (Discrete.functor (fun _ : I => 𝟙_ LightCondAb))
    (fun _ => int_isLightSolid)

def power (I : Type) : Solid := ⟨zPower I, power_solid I⟩

abbrev spower (I : Type) : SolidMon := power I

def reindex {I J : Type} (e : I ≃ J) : zPower I ≅ zPower J :=
  Pi.reindex e (fun _ => 𝟙_ LightCondAb)

def reindexSolid {I J : Type} (e : I ≃ J) : spower I ≅ spower J :=
  solid.isoMk (X := power I) (Y := power J) (reindex e)

def doublePower (I J : Type) : (∏ᶜ (fun _ : I => zPower J)) ≅ zPower (I × J) :=
  piPiIso (fun _ : I => J) (fun _ _ => 𝟙_ LightCondAb) ≪≫
    reindex (Equiv.sigmaEquivProd I J)

def finitePowerRight (I J : Type) [Finite J] : zPower I ⊗ zPower J ≅ zPower (I × J) := by
  let F := tensorLeft (zPower I)
  let e := PreservesProduct.iso F (fun _ : J => 𝟙_ LightCondAb)
  let d : (∏ᶜ (fun _ : J => zPower I ⊗ 𝟙_ LightCondAb)) ≅ ∏ᶜ (fun _ : J => zPower I) :=
    Pi.mapIso (fun _ => ρ_ (zPower I))
  exact e ≪≫ d ≪≫ doublePower J I ≪≫ reindex (Equiv.prodComm J I)

def finiteTensor (I J : Type) [Finite J] :
    spower I ⊗ spower J ≅ spower (I × J) :=
  let c := asIso (reflection.counit.app (power (I × J)))
  let a : monoidalReflection.obj (zPower (I × J)) ≅ spower (I × J) := c
  compareTensor (power I) (power J) ≪≫
    monoidalReflection.mapIso (finitePowerRight I J) ≪≫ a

def enumerate (I : Type) [Countable I] [Infinite I] : I ≃ ℕ :=
  let : Denumerable I := (nonempty_denumerable I).some
  Denumerable.eqv I

def tensorInfinite (I J : Type) [Countable I] [Countable J] [Infinite I] [Infinite J] :
    spower I ⊗ spower J ≅ spower (I × J) :=
  let a := enumerate I
  let b := enumerate J
  let e : ℕ ≃ I × J := Nat.pairEquiv.symm.trans (Equiv.prodCongr a.symm b.symm)
  (reindexSolid a ⊗ᵢ reindexSolid b) ≪≫ Smash.solidSquare ≪≫ reindexSolid e

/-- Both factors are actual products in LightCondAb, endowed with their
solid structure. Tensor is the symmetric monoidal localization. -/
def tensorPowers (I J : Type) [Countable I] [Countable J] :
    spower I ⊗ spower J ≅ spower (I × J) := by
  cases fintypeOrInfinite J with
  | inl _ => exact finiteTensor I J
  | inr hJ =>
    cases fintypeOrInfinite I with
    | inl _ => exact (β_ _ _) ≪≫ finiteTensor J I ≪≫ reindexSolid (Equiv.prodComm J I)
    | inr hI => exact tensorInfinite I J

/-- Internal Hom out of a countable power agrees, on solid targets, with
an exact unbounded internal-Hom model on cohomology. -/
def nullModel {M : LightCondAb} (h : IsLightSolid M) :
    (ihom (zPower ℕ)).obj M ≅ (ihom (nullSeqQuotientMod ℤ)).obj M :=
  have := (solid_iff_unitSequence _).mp h
  let e := asIso ((MonoidalClosed.pre unitSequence).app M)
  e

def derivedNullCohomology [HasDerivedCategory LightCondAb]
    {K : DerivedCategory LightCondAb} (h : IsDerivedLightSolid K) (n : ℤ) :
    (DerivedCategory.homologyFunctor LightCondAb n).obj
        ((derivedInternalHom (nullSeqQuotientMod ℤ)).obj K) ≅
      (ihom (zPower ℕ)).obj ((DerivedCategory.homologyFunctor LightCondAb n).obj K) :=
  (derivedInternalHomHomologyIso (nullSeqQuotientMod ℤ) n).app K ≪≫
    (nullModel ((isDerivedLightSolid_iff_homology K).mp h n)).symm

end CondensedAnalytic.LiquidTheory
