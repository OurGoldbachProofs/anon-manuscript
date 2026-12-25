import DerivedCondensed.Basic.DerivedAdjunction
import DerivedCondensed.Light.NullSeq
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.Condensed.Light.AB

/-!
# Derived Internal Hom, Sheaf Cohomology & Derived Limits (`DerivedCondensed.Light.DerivedInternalHom`)

Provides the Layer-2 derived functor infrastructure on `LightCondMod.{0} R`:

1. **Unbounded exact derived internal hom** `derivedInternalHom P := (ihom P).mapDerivedCategory`
   for every internally projective `P : LightCondMod.{0} R` (commuting with all cohomology functors
   `H^n` on unbounded `DerivedCategory (LightCondMod.{0} R)`).
2. **Unbounded exact countable derived products** `derivedCountableProd R` on
   `DerivedCategory (Discrete ℕ ⥤ LightCondMod.{0} R) ⥤ DerivedCategory (LightCondMod.{0} R)`,
   constructed from Mathlib's `CountableAB4Star (LightCondMod.{0} R)` (`lim` is exact!),
   commuting with all `H^n`.
3. **General bounded-below right derived functors** on `DerivedCategory.Plus (LightCondMod.{0} R)`
   via `IsGrothendieckAbelian.{0} (LightCondMod.{0} R) → EnoughInjectives`:
   - `rightDerivedInternalHomPlus A : D^+(LightCondMod R) ⥤ D^+(LightCondMod R)` for ALL `A`
     (not only internally projective `A`!),
   - `derivedSectionsPlus R S : D^+(LightCondMod R) ⥤ D^+(ModuleCat R)` (sheaf cohomology
     `R^+ Γ(S, -)` on every `S : LightProfinite.{0}`),
   - `derivedLimPlus J : D^+(J ⥤ LightCondMod R) ⥤ D^+(LightCondMod R)` (including `R^+ lim` for
     inverse systems `J = ℕᵒᵖ`!).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace DerivedCondensed.Light

open CategoryTheory Limits MonoidalClosed LightCondensed

section UnboundedExactInternalHom

variable {R : Type} [CommRing R] [HasDerivedCategory (LightCondMod.{0} R)]

/-- Unbounded derived internal hom `R ihom(P, -) : D(LightCondMod R) ⥤ D(LightCondMod R)` for
any internally projective `P : LightCondMod.{0} R`. Because `ihom P` is exact, no injective
resolution is required and the functor is defined on the full unbounded derived category. -/
noncomputable abbrev derivedInternalHom (P : LightCondMod.{0} R) [InternallyProjective P] :
    DerivedCategory (LightCondMod.{0} R) ⥤ DerivedCategory (LightCondMod.{0} R) :=
  (ihom P).mapDerivedCategory

/-- Derived precomposition `R ihom(Q, -) ⟶ R ihom(P, -)` induced by `φ : P ⟶ Q` between
internally projective light condensed modules. -/
noncomputable abbrev derivedInternalHomPre {P Q : LightCondMod.{0} R}
    [InternallyProjective P] [InternallyProjective Q] (φ : P ⟶ Q) :
    derivedInternalHom Q ⟶ derivedInternalHom P :=
  (MonoidalClosed.pre φ).mapDerivedCategory

/-- `derivedInternalHom P` commutes with cohomology at every degree `n : ℤ`. -/
noncomputable def derivedInternalHomHomologyIso (P : LightCondMod.{0} R)
    [InternallyProjective P] (n : ℤ) :
    derivedInternalHom P ⋙ DerivedCategory.homologyFunctor (LightCondMod.{0} R) n ≅
      DerivedCategory.homologyFunctor (LightCondMod.{0} R) n ⋙ ihom P :=
  DerivedCondensed.mapDerivedCategoryHomologyIso (ihom P) n

/-- `derivedInternalHom P` agrees with `ihom P` on objects concentrated in a single degree `n`. -/
noncomputable def derivedInternalHomSingleIso (P : LightCondMod.{0} R)
    [InternallyProjective P] (n : ℤ) :
    DerivedCategory.singleFunctor (LightCondMod.{0} R) n ⋙ derivedInternalHom P ≅
      ihom P ⋙ DerivedCategory.singleFunctor (LightCondMod.{0} R) n :=
  (ihom P).mapDerivedCategorySingleFunctor n

end UnboundedExactInternalHom

section UnboundedCountableDerivedProducts

variable (R : Type) [CommRing R]

/-- The countable product functor `lim : (Discrete ℕ ⥤ LightCondMod.{0} R) ⥤ LightCondMod.{0} R`
is additive. -/
noncomputable instance countableLim_additive :
    (lim (J := Discrete ℕ) (C := LightCondMod.{0} R)).Additive := by
  have : PreservesBinaryBiproducts (lim (J := Discrete ℕ) (C := LightCondMod.{0} R)) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- The countable product functor preserves finite colimits by Mathlib's `CountableAB4Star`. -/
noncomputable instance countableLim_preservesFiniteColimits :
    PreservesFiniteColimits (lim (J := Discrete ℕ) (C := LightCondMod.{0} R)) :=
  (CountableAB4Star.ofShape (C := LightCondMod.{0} R) ℕ).preservesFiniteColimits

/-- Unbounded exact countable derived product functor
`∏^L_ℕ : D(Discrete ℕ ⥤ LightCondMod R) ⥤ D(LightCondMod R)`. -/
noncomputable def derivedCountableProd
    [HasDerivedCategory (Discrete ℕ ⥤ LightCondMod.{0} R)]
    [HasDerivedCategory (LightCondMod.{0} R)] :
    DerivedCategory (Discrete ℕ ⥤ LightCondMod.{0} R) ⥤
      DerivedCategory (LightCondMod.{0} R) :=
  (lim (J := Discrete ℕ) (C := LightCondMod.{0} R)).mapDerivedCategory

/-- Countable derived products commute with cohomology `H^n` at every degree `n : ℤ`. -/
noncomputable def derivedCountableProdHomologyIso
    [HasDerivedCategory (Discrete ℕ ⥤ LightCondMod.{0} R)]
    [HasDerivedCategory (LightCondMod.{0} R)] (n : ℤ) :
    derivedCountableProd R ⋙ DerivedCategory.homologyFunctor (LightCondMod.{0} R) n ≅
      DerivedCategory.homologyFunctor (Discrete ℕ ⥤ LightCondMod.{0} R) n ⋙
        lim (J := Discrete ℕ) (C := LightCondMod.{0} R) :=
  DerivedCondensed.mapDerivedCategoryHomologyIso
    (lim (J := Discrete ℕ) (C := LightCondMod.{0} R)) n

end UnboundedCountableDerivedProducts

section GeneralBoundedBelowDerivedFunctors

/-- Evaluation at a light profinite set `S : LightProfinite.{0}` as an additive functor
`Γ(S, -) : LightCondMod.{0} R ⥤ ModuleCat.{0} R`. -/
noncomputable def sectionsFunctor (R : Type) [CommRing R] (S : LightProfinite.{0}) :
    LightCondMod.{0} R ⥤ ModuleCat.{0} R :=
  sheafToPresheaf (coherentTopology LightProfinite.{0}) (ModuleCat.{0} R) ⋙
    (evaluation LightProfinite.{0}ᵒᵖ (ModuleCat.{0} R)).obj (Opposite.op S)

/-- `sectionsFunctor R S` preserves finite limits (limits of sheaves are computed objectwise). -/
noncomputable instance sectionsFunctor_preservesFiniteLimits (R : Type) [CommRing R]
    (S : LightProfinite.{0}) :
    PreservesFiniteLimits (sectionsFunctor R S) := by
  unfold sectionsFunctor
  infer_instance

/-- `sectionsFunctor R S` is an additive functor. -/
noncomputable instance sectionsFunctor_additive (R : Type) [CommRing R]
    (S : LightProfinite.{0}) :
    (sectionsFunctor R S).Additive := by
  have : PreservesBinaryBiproducts (sectionsFunctor R S) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- General bounded-below right derived internal hom
`R^+ ihom(A, -) : D^+(LightCondMod R) ⥤ D^+(LightCondMod R)` for **every**
`A : LightCondMod.{0} R` (via `IsGrothendieckAbelian → EnoughInjectives`). -/
noncomputable def rightDerivedInternalHomPlus
    {R : Type} [CommRing R] [HasDerivedCategory (LightCondMod.{0} R)]
    (A : LightCondMod.{0} R) :
    DerivedCategory.Plus (LightCondMod.{0} R) ⥤
      DerivedCategory.Plus (LightCondMod.{0} R) :=
  (ihom A).rightDerivedFunctorPlus

/-- General bounded-below derived sheaf cohomology
`R^+ Γ(S, -) : D^+(LightCondMod R) ⥤ D^+(ModuleCat R)` for every `S : LightProfinite.{0}`. -/
noncomputable def derivedSectionsPlus
    (R : Type) [CommRing R]
    [HasDerivedCategory (LightCondMod.{0} R)]
    [HasDerivedCategory (ModuleCat.{0} R)]
    (S : LightProfinite.{0}) :
    DerivedCategory.Plus (LightCondMod.{0} R) ⥤
      DerivedCategory.Plus (ModuleCat.{0} R) :=
  (sectionsFunctor R S).rightDerivedFunctorPlus

/-- For any small diagram category `J : Type`, the diagram category `J ⥤ LightCondMod.{0} R`
is Grothendieck abelian (via `Sheaf (⊥ : GrothendieckTopology Jᵒᵖ) ≌ J ⥤ LightCondMod R`),
hence has enough injectives. -/
noncomputable instance diagram_isGrothendieckAbelian
    {R : Type} [CommRing R] (J : Type) [SmallCategory J] :
    IsGrothendieckAbelian.{0} (J ⥤ LightCondMod.{0} R) := by
  let e : Sheaf (⊥ : GrothendieckTopology Jᵒᵖ) (LightCondMod.{0} R) ≌
      (J ⥤ LightCondMod.{0} R) :=
    (sheafBotEquivalence (C := Jᵒᵖ) (LightCondMod.{0} R)).trans
      (opOpEquivalence J).congrLeft
  exact IsGrothendieckAbelian.of_equivalence e

/-- The limit functor `lim : (J ⥤ LightCondMod.{0} R) ⥤ LightCondMod.{0} R` is additive. -/
noncomputable instance diagramLim_additive
    {R : Type} [CommRing R] (J : Type) [SmallCategory J] :
    (lim (J := J) (C := LightCondMod.{0} R)).Additive := by
  have : PreservesBinaryBiproducts (lim (J := J) (C := LightCondMod.{0} R)) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- Bounded-below derived inverse limit functor
`R^+ lim_J : D^+(J ⥤ LightCondMod R) ⥤ D^+(LightCondMod R)` for every small diagram `J : Type`
(specializing to `J = ℕᵒᵖ` for sequential derived inverse limits `R^+ lim`). -/
noncomputable def derivedLimPlus
    {R : Type} [CommRing R]
    (J : Type) [SmallCategory J]
    [HasDerivedCategory (J ⥤ LightCondMod.{0} R)]
    [HasDerivedCategory (LightCondMod.{0} R)] :
    DerivedCategory.Plus (J ⥤ LightCondMod.{0} R) ⥤
      DerivedCategory.Plus (LightCondMod.{0} R) :=
  (lim (J := J) (C := LightCondMod.{0} R)).rightDerivedFunctorPlus

end GeneralBoundedBelowDerivedFunctors

end DerivedCondensed.Light
