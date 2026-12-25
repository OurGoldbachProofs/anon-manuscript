import DerivedCondensed.Basic.ConeOrthogonal
import DerivedCondensed.Light.DerivedSolid

/-!
# Light Derived Analytic Ring Structures (`DerivedCondensed.AnalyticRing.LightAnalyticRing`)

Provides two clean, complementary Layer-2 interfaces for analytic ring structures on
`LightCondMod.{0} R`:

1. **`LightPreAnalyticRing R`**: general morphism-generated pre-analytic structure
   (test morphisms `f : ∀ i : ι, A i ⟶ B i` in `LightCondMod.{0} R`), whose derived-complete
   objects `IsDerivedComplete` ALWAYS form a **triangulated subcategory** of
   `DerivedCategory (LightCondMod.{0} R)` with exact `Ext^m` characterization in degree `0` and
   short-exact 2-out-of-3 closure.
2. **`LightEndoAnalyticStructure R`**: Clausen–Scholze's internally-projective endo-local
   presentation `(P, φ : P ⟶ P)` with `[InternallyProjective P]` and
   `[PreservesFiniteLimits (tensorLeft P)]`, whose derived-complete category
   `D_𝒜(R) ⊆ DerivedCategory (LightCondMod.{0} R)` automatically carries:
   - a **triangulated subcategory** structure,
   - a canonical **induced t-structure** (`HasInducedTStructure DerivedCategory.TStructure.t`),
   - **degreewise cohomology detection** (`K ∈ D_𝒜 ↔ ∀ n, H^n(K) ∈ 𝒜`),
   - **tensor-hom Yoneda equivalence** on `Hom_D(P ⊗^L L, K)`,
   - **countable derived product closure** (from `CountableAB4Star`),
   - **all small abelian limits** and **higher `Ext^n(P ⊗ A, M)` bijections**.

Concrete verified instances:
- `trivialLightAnalyticStructure R` (discrete / trivial structure, all complexes complete),
- `lightSolidAnalyticStructure R` (Clausen–Scholze's light solid analytic ring `R_■`),
- `lightGaseousAnalyticStructure R r` (Clausen–Scholze's gaseous structure `(R, 1 - r · shift)`
  on `R[ℕ∪{∞}]`, giving `D_gas(R, r)` as a triangulated subcategory with induced t-structure!).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace DerivedCondensed.AnalyticRing

open CategoryTheory Limits MonoidalCategory MonoidalClosed LightCondensed Abelian
open DerivedCondensed.Light

section GeneralLightPreAnalyticRing

/-- A general morphism-generated **light pre-analytic ring** structure over a commutative ring `R`,
presented by a family of generating test/completion morphisms `f i : A i ⟶ B i` in
`LightCondMod.{0} R`. -/
structure LightPreAnalyticRing (R : Type) [CommRing R] where
  Index : Type
  src : Index → LightCondMod.{0} R
  tgt : Index → LightCondMod.{0} R
  testMap : ∀ i : Index, src i ⟶ tgt i

namespace LightPreAnalyticRing

variable {R : Type} [CommRing R] (𝒜 : LightPreAnalyticRing R)

/-- Abelian completeness: `M : LightCondMod.{0} R` is `𝒜`-complete if precomposition with every
`𝒜.testMap i` is bijective on `Hom`. -/
def IsComplete (M : LightCondMod.{0} R) : Prop :=
  ∀ i : 𝒜.Index, Function.Bijective (fun g : 𝒜.tgt i ⟶ M => 𝒜.testMap i ≫ g)

/-- Derived completeness: an unbounded complex `K : DerivedCategory (LightCondMod.{0} R)` is
derived `𝒜`-complete if precomposition with `(𝒜.testMap i)[0]` is bijective on `Hom_D(-, K⟦n⟧)`
for every `i` and `n : ℤ`. -/
def derivedCompleteProperty [HasDerivedCategory (LightCondMod.{0} R)] :
    ObjectProperty (DerivedCategory (LightCondMod.{0} R)) :=
  DerivedCondensed.derivedMorphismLocalProperty
    (fun i => (DerivedCategory.singleFunctor (LightCondMod.{0} R) 0).map (𝒜.testMap i))

/-- Proposition alias for derived `𝒜`-completeness. -/
def IsDerivedComplete [HasDerivedCategory (LightCondMod.{0} R)]
    (K : DerivedCategory (LightCondMod.{0} R)) : Prop :=
  𝒜.derivedCompleteProperty K

/-- Derived `𝒜`-complete complexes form a **triangulated subcategory** of
`DerivedCategory (LightCondMod.{0} R)`. -/
instance derivedCompleteProperty_isTriangulated [HasDerivedCategory (LightCondMod.{0} R)] :
    𝒜.derivedCompleteProperty.IsTriangulated :=
  DerivedCondensed.derivedMorphismLocalProperty_isTriangulated _

/-- Single-degree `Ext` characterization of derived `𝒜`-completeness. -/
theorem isDerivedComplete_single_iff_ext [HasDerivedCategory (LightCondMod.{0} R)]
    (M : LightCondMod.{0} R) :
    𝒜.IsDerivedComplete ((DerivedCategory.singleFunctor (LightCondMod.{0} R) 0).obj M) ↔
      ∀ (i : 𝒜.Index) (m : ℕ),
        Function.Bijective (fun e : Ext.{0} (𝒜.tgt i) M m =>
          (Ext.mk₀ (𝒜.testMap i)).comp e (zero_add m)) :=
  DerivedCondensed.isDerivedMorphismLocal_single_iff_ext 𝒜.testMap M

/-- Derived completeness in degree `0` implies abelian completeness. -/
theorem isComplete_of_isDerivedComplete_single [HasDerivedCategory (LightCondMod.{0} R)]
    (M : LightCondMod.{0} R)
    (h : 𝒜.IsDerivedComplete ((DerivedCategory.singleFunctor (LightCondMod.{0} R) 0).obj M)) :
    𝒜.IsComplete M :=
  fun i => DerivedCondensed.isDerivedMorphismLocal_single_zero 𝒜.testMap M h i

end LightPreAnalyticRing

end GeneralLightPreAnalyticRing

section EndoLocalAnalyticStructure

/-- An **endo-local light analytic structure** over `R`: an internally projective, flat generator
`P : LightCondMod.{0} R` equipped with an endomorphism `φ : P ⟶ P`. Examples include both light
solid (`P = P_R, φ = 1 - shift_P`) and light gaseous (`P = R[ℕ∪{∞}], φ = 1 - r · shift`). -/
structure LightEndoAnalyticStructure (R : Type) [CommRing R] where
  generator : LightCondMod.{0} R
  [instInternallyProjective : InternallyProjective generator]
  [instFlat : PreservesFiniteLimits (tensorLeft generator)]
  endo : generator ⟶ generator

attribute [instance] LightEndoAnalyticStructure.instInternallyProjective
attribute [instance] LightEndoAnalyticStructure.instFlat

namespace LightEndoAnalyticStructure

variable {R : Type} [CommRing R] (𝒜 : LightEndoAnalyticStructure R)

/-- Abelian `𝒜`-completeness (`IsEndoLocal 𝒜.endo M`). -/
def IsComplete (M : LightCondMod.{0} R) : Prop :=
  IsEndoLocal 𝒜.endo M

/-- Derived `𝒜`-completeness on unbounded `DerivedCategory (LightCondMod.{0} R)`. -/
def IsDerivedComplete [HasDerivedCategory (LightCondMod.{0} R)]
    (K : DerivedCategory (LightCondMod.{0} R)) : Prop :=
  IsDerivedEndoLocal 𝒜.endo K

/-- The derived-complete subcategory `D_𝒜(R) ⊆ DerivedCategory (LightCondMod.{0} R)`. -/
abbrev derivedCompleteProperty [HasDerivedCategory (LightCondMod.{0} R)] :
    ObjectProperty (DerivedCategory (LightCondMod.{0} R)) :=
  derivedEndoLocalProperty 𝒜.endo

instance derivedCompleteProperty_isTriangulated [HasDerivedCategory (LightCondMod.{0} R)] :
    𝒜.derivedCompleteProperty.IsTriangulated :=
  derivedEndoLocalProperty_isTriangulated 𝒜.endo

instance derivedCompleteProperty_hasInducedTStructure [HasDerivedCategory (LightCondMod.{0} R)] :
    𝒜.derivedCompleteProperty.HasInducedTStructure DerivedCategory.TStructure.t :=
  derivedEndoLocalProperty_hasInducedTStructure 𝒜.endo

/-- Cohomology detection: `K ∈ D_𝒜(R)` iff `H^n(K)` is `𝒜`-complete for every `n : ℤ`. -/
theorem isDerivedComplete_iff_homology [HasDerivedCategory (LightCondMod.{0} R)]
    (K : DerivedCategory (LightCondMod.{0} R)) :
    𝒜.IsDerivedComplete K ↔
      ∀ n : ℤ, 𝒜.IsComplete ((DerivedCategory.homologyFunctor (LightCondMod.{0} R) n).obj K) :=
  isDerivedEndoLocal_iff_homology 𝒜.endo K

/-- Tensor-hom Yoneda characterization for `D_𝒜(R)`. -/
theorem isDerivedComplete_iff_hom_bijective [HasDerivedCategory (LightCondMod.{0} R)]
    (K : DerivedCategory (LightCondMod.{0} R)) :
    𝒜.IsDerivedComplete K ↔
      ∀ L : DerivedCategory (LightCondMod.{0} R),
        Function.Bijective
          (fun f : (tensorLeft 𝒜.generator).mapDerivedCategory.obj L ⟶ K =>
            ((tensoringLeft (LightCondMod.{0} R)).map 𝒜.endo).mapDerivedCategory.app L ≫ f) :=
  isDerivedEndoLocal_iff_hom_bijective 𝒜.endo K

/-- Countable derived products preserve `D_𝒜(R)`. -/
theorem isDerivedComplete_derivedCountableProd
    [HasDerivedCategory (Discrete ℕ ⥤ LightCondMod.{0} R)]
    [HasDerivedCategory (LightCondMod.{0} R)]
    (K : DerivedCategory (Discrete ℕ ⥤ LightCondMod.{0} R))
    (hK : ∀ k : ℕ,
      𝒜.IsDerivedComplete
        (((evaluation (Discrete ℕ) (LightCondMod.{0} R)).obj ⟨k⟩).mapDerivedCategory.obj K)) :
    𝒜.IsDerivedComplete ((derivedCountableProd R).obj K) :=
  isDerivedEndoLocal_derivedCountableProd 𝒜.endo K hK

/-- Higher `Ext^n` bijection for any `𝒜`-complete module `M`. -/
theorem isComplete_ext_bijective {M : LightCondMod.{0} R} (hM : 𝒜.IsComplete M)
    (A : LightCondMod.{0} R) (n : ℕ) :
    Function.Bijective (fun e : Ext.{0} (𝒜.generator ⊗ A) M n =>
      (Ext.mk₀ (𝒜.endo ▷ A)).comp e (zero_add n)) :=
  ext_precomp_bijective_of_isEndoLocal hM A n

/-- Every small limit of `𝒜`-complete modules is `𝒜`-complete. -/
theorem isComplete_limit {J : Type} [SmallCategory J]
    (F : J ⥤ LightCondMod.{0} R) (hF : ∀ j : J, 𝒜.IsComplete (F.obj j)) :
    𝒜.IsComplete (limit F) :=
  isEndoLocal_limit 𝒜.endo F hF

end LightEndoAnalyticStructure

end EndoLocalAnalyticStructure

section ConcreteLightAnalyticStructures

/-- Canonical `R`-linear enrichment on `LightCondMod.{0} R` (scalar multiplication on morphisms
is defined objectwise on sections in `ModuleCat.{0} R`). -/
noncomputable instance lightCondMod_linear (R : Type) [CommRing R] :
    Linear R (LightCondMod.{0} R) where
  homModule M N :=
    { smul := fun r f =>
        ⟨{ app := fun S => r • f.hom.app S
           naturality := fun S T u => by
             rw [Linear.comp_smul, Linear.smul_comp, f.hom.naturality u] }⟩
      one_smul := fun f => by
        apply Sheaf.hom_ext; apply NatTrans.ext; funext S; exact one_smul R (f.hom.app S)
      mul_smul := fun r s f => by
        apply Sheaf.hom_ext; apply NatTrans.ext; funext S; exact mul_smul r s (f.hom.app S)
      smul_zero := fun r => by
        apply Sheaf.hom_ext; apply NatTrans.ext; funext S; exact smul_zero r
      smul_add := fun r f g => by
        apply Sheaf.hom_ext; apply NatTrans.ext; funext S; exact smul_add r (f.hom.app S) (g.hom.app S)
      add_smul := fun r s f => by
        apply Sheaf.hom_ext; apply NatTrans.ext; funext S; exact add_smul r s (f.hom.app S)
      zero_smul := fun f => by
        apply Sheaf.hom_ext; apply NatTrans.ext; funext S; exact zero_smul R (f.hom.app S) }
  smul_comp := fun _ _ _ r f g => by
    apply Sheaf.hom_ext; apply NatTrans.ext; funext S
    exact Linear.smul_comp _ _ _ r (f.hom.app S) (g.hom.app S)
  comp_smul := fun _ _ _ f r g => by
    apply Sheaf.hom_ext; apply NatTrans.ext; funext S
    exact Linear.comp_smul _ _ _ (f.hom.app S) r (g.hom.app S)

variable (R : Type) [CommRing R]

/-- The **trivial** light analytic structure on `R`, presented by `(R[ℕ∪{∞}], 𝟙)` (where every
complex in `D(LightCondMod R)` is derived complete). -/
noncomputable def trivialLightAnalyticStructure : LightEndoAnalyticStructure R where
  generator := freeNullSeqMod R
  endo := 𝟙 (freeNullSeqMod R)

/-- Every complex is derived complete for `trivialLightAnalyticStructure R`. -/
theorem trivialLightAnalyticStructure_all_complete
    [HasDerivedCategory (LightCondMod.{0} R)]
    (K : DerivedCategory (LightCondMod.{0} R)) :
    (trivialLightAnalyticStructure R).IsDerivedComplete K := by
  rw [(trivialLightAnalyticStructure R).isDerivedComplete_iff_homology]
  intro n
  change IsIso ((MonoidalClosed.pre (𝟙 (freeNullSeqMod R))).app _)
  rw [MonoidalClosed.pre_id]
  change IsIso (𝟙 _)
  infer_instance

/-- Clausen–Scholze's **light solid analytic ring** `R_■` (for `R = ℤ`, `ℤ_■`), presented by
`(P_R, 1 - shift_P)`. -/
noncomputable def lightSolidAnalyticStructure : LightEndoAnalyticStructure R where
  generator := nullSeqQuotientMod R
  endo := nullSeqSolidOp R

/-- Derived completeness for `lightSolidAnalyticStructure R` is literally `IsDerivedLightSolid`. -/
theorem isDerivedComplete_lightSolid_iff [HasDerivedCategory (LightCondMod.{0} R)]
    (K : DerivedCategory (LightCondMod.{0} R)) :
    (lightSolidAnalyticStructure R).IsDerivedComplete K ↔ IsDerivedLightSolid K :=
  Iff.rfl

/-- Clausen–Scholze's **light gaseous analytic structure** `(R, 1 - r · shift)` on `R[ℕ∪{∞}]`
for any scalar `r : R` (e.g., `r = q` or `r = T` in gaseous/liquid rings).
Automatically carries a triangulated derived category `D_gas(R, r)`, induced t-structure,
degreewise cohomology detection, and countable derived product closure! -/
noncomputable def lightGaseousAnalyticStructure (r : R) : LightEndoAnalyticStructure R where
  generator := freeNullSeqMod R
  endo := 𝟙 (freeNullSeqMod R) - r • freeNullSeqShift R

/-- Degreewise cohomology detection for the gaseous derived category `D_gas(R, r)`. -/
theorem isDerivedComplete_gaseous_iff_homology [HasDerivedCategory (LightCondMod.{0} R)]
    (r : R) (K : DerivedCategory (LightCondMod.{0} R)) :
    (lightGaseousAnalyticStructure R r).IsDerivedComplete K ↔
      ∀ n : ℤ, IsEndoLocal (𝟙 (freeNullSeqMod R) - r • freeNullSeqShift R)
        ((DerivedCategory.homologyFunctor (LightCondMod.{0} R) n).obj K) :=
  (lightGaseousAnalyticStructure R r).isDerivedComplete_iff_homology K

end ConcreteLightAnalyticStructures

end DerivedCondensed.AnalyticRing
