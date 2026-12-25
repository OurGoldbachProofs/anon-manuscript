import DerivedCondensed.Basic.DerivedAdjunction
import DerivedCondensed.Light.Flatness
import DerivedCondensed.Light.DerivedInternalHom
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.Data.List.TFAE

/-!
# Derived Light Solid Modules: 5-Way TFAE, Induced t-Structure & Countable Derived Products

Formalizes the core Layer-2 derived theory of Clausen–Scholze's *Analytic Stacks* (Lecture 5)
in the full unbounded derived category `DerivedCategory (LightCondMod.{0} R)`:

1. **Derived `φ`-locality & derived light solidity**:
   `IsDerivedEndoLocal φ K` (`IsIso ((derivedInternalHomPre φ).app K)`) and
   `IsDerivedLightSolid K := IsDerivedEndoLocal (nullSeqSolidOp R) K`.
2. **Triangulated subcategory & induced t-structure**:
   Both `derivedEndoLocalProperty φ` and `derivedLightSolidProperty R` are triangulated
   subcategories of `DerivedCategory (LightCondMod.{0} R)` carrying a canonical induced
   t-structure (`HasInducedTStructure DerivedCategory.TStructure.t`).
3. **Fundamental 5-Way TFAE (`isDerivedLightSolid_tfae`)**: for any unbounded complex
   `K : DerivedCategory (LightCondMod.{0} R)`, the following are equivalent:
   - `(1)` `IsDerivedLightSolid K` (`1 - shift` iso on `R ihom(P_R, K)`),
   - `(2)` `∀ n : ℤ, IsLightSolid (H^n(K))`,
   - `(3)` `∀ L : D(LightCondMod R), precomp with P_R ⊗^L L → P_R ⊗^L L is bijective on Hom_D(-, K)`,
   - `(4)` `∀ n : ℤ, IsDerivedLightSolid (singleFunctor 0 (H^n(K)))`,
   - `(5)` `∀ n : ℤ, IsDerivedLightSolid (truncLE n K) ∧ IsDerivedLightSolid (truncGE n K)`.
4. **Abelian bridge & higher `Ext`**:
   - `IsDerivedLightSolid (singleFunctor n M) ↔ IsLightSolid M`,
   - 2-out-of-3 on short exact sequences in `LightCondMod.{0} R`,
   - Higher `Ext^n(P_R ⊗ A, M)` bijections for every light solid `M`, every `A` (in particular
     `A = R[S]` for `S : LightProfinite.{0}`), and every `n : ℕ`.
5. **Limits & countable derived products**:
   - Every small limit of `φ`-local (resp. light solid) modules in `LightCondMod.{0} R` is
     `φ`-local (resp. light solid),
   - Every countable derived product `derivedCountableProd R` (built from `CountableAB4Star`)
     of derived `φ`-local (resp. derived light solid) complexes is derived `φ`-local
     (resp. derived light solid)!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace DerivedCondensed.Light

open CategoryTheory Limits MonoidalCategory MonoidalClosed Functor LightCondensed Abelian

section DefinitionsAndTriangulated

variable {R : Type} [CommRing R] [HasDerivedCategory (LightCondMod.{0} R)]

/-- An unbounded complex `K : DerivedCategory (LightCondMod.{0} R)` is **derived `φ`-local**
(for an endomorphism `φ : P ⟶ P` of an internally projective `P`) if the derived precomposition
`(derivedInternalHomPre φ).app K : R ihom(P, K) ⟶ R ihom(P, K)` is an isomorphism. -/
def IsDerivedEndoLocal {P : LightCondMod.{0} R} [InternallyProjective P] (φ : P ⟶ P)
    (K : DerivedCategory (LightCondMod.{0} R)) : Prop :=
  IsIso ((derivedInternalHomPre φ).app K)

/-- An unbounded complex `K : DerivedCategory (LightCondMod.{0} R)` is **derived light solid**
if `1 - shift_P` induces an isomorphism on `R ihom(P_R, K)`. -/
def IsDerivedLightSolid (K : DerivedCategory (LightCondMod.{0} R)) : Prop :=
  IsDerivedEndoLocal (nullSeqSolidOp R) K

/-- Object property of derived `φ`-local complexes in `DerivedCategory (LightCondMod.{0} R)`. -/
abbrev derivedEndoLocalProperty {P : LightCondMod.{0} R} [InternallyProjective P] (φ : P ⟶ P) :
    ObjectProperty (DerivedCategory (LightCondMod.{0} R)) :=
  DerivedCondensed.isIsoNatTransProperty (derivedInternalHomPre φ)

/-- Object property of derived light solid complexes in `DerivedCategory (LightCondMod.{0} R)`. -/
abbrev derivedLightSolidProperty (R : Type) [CommRing R] [HasDerivedCategory (LightCondMod.{0} R)] :
    ObjectProperty (DerivedCategory (LightCondMod.{0} R)) :=
  derivedEndoLocalProperty (nullSeqSolidOp R)

instance derivedEndoLocalProperty_isTriangulated {P : LightCondMod.{0} R}
    [InternallyProjective P] (φ : P ⟶ P) :
    (derivedEndoLocalProperty φ).IsTriangulated :=
  inferInstanceAs (DerivedCondensed.isIsoNatTransProperty (derivedInternalHomPre φ)).IsTriangulated

instance derivedLightSolidProperty_isTriangulated :
    (derivedLightSolidProperty R).IsTriangulated :=
  inferInstanceAs (derivedEndoLocalProperty (nullSeqSolidOp R)).IsTriangulated

instance derivedEndoLocalProperty_hasInducedTStructure {P : LightCondMod.{0} R}
    [InternallyProjective P] (φ : P ⟶ P) :
    (derivedEndoLocalProperty φ).HasInducedTStructure DerivedCategory.TStructure.t :=
  DerivedCondensed.isIsoNatTransProperty_hasInducedTStructure (MonoidalClosed.pre φ)

instance derivedLightSolidProperty_hasInducedTStructure :
    (derivedLightSolidProperty R).HasInducedTStructure DerivedCategory.TStructure.t :=
  derivedEndoLocalProperty_hasInducedTStructure (nullSeqSolidOp R)

end DefinitionsAndTriangulated

section CohomologyAndYonedaCharacterizations

variable {R : Type} [CommRing R] [HasDerivedCategory (LightCondMod.{0} R)]

/-- Derived `φ`-locality is detected degreewise on cohomology:
`IsDerivedEndoLocal φ K ↔ ∀ n : ℤ, IsEndoLocal φ (H^n(K))`. -/
theorem isDerivedEndoLocal_iff_homology {P : LightCondMod.{0} R} [InternallyProjective P]
    (φ : P ⟶ P) (K : DerivedCategory (LightCondMod.{0} R)) :
    IsDerivedEndoLocal φ K ↔
      ∀ n : ℤ, IsEndoLocal φ ((DerivedCategory.homologyFunctor (LightCondMod.{0} R) n).obj K) :=
  DerivedCondensed.isIso_mapDerivedCategory_app_iff_homology (MonoidalClosed.pre φ) K

/-- Derived light solidity is detected degreewise on cohomology:
`IsDerivedLightSolid K ↔ ∀ n : ℤ, IsLightSolid (H^n(K))`. -/
theorem isDerivedLightSolid_iff_homology (K : DerivedCategory (LightCondMod.{0} R)) :
    IsDerivedLightSolid K ↔
      ∀ n : ℤ, IsLightSolid ((DerivedCategory.homologyFunctor (LightCondMod.{0} R) n).obj K) :=
  isDerivedEndoLocal_iff_homology (nullSeqSolidOp R) K

/-- Single-degree bridge: `M[n]` is derived `φ`-local iff `M` is `φ`-local. -/
theorem isDerivedEndoLocal_single_iff {P : LightCondMod.{0} R} [InternallyProjective P]
    (φ : P ⟶ P) (M : LightCondMod.{0} R) (n : ℤ) :
    IsDerivedEndoLocal φ ((DerivedCategory.singleFunctor (LightCondMod.{0} R) n).obj M) ↔
      IsEndoLocal φ M := by
  rw [isDerivedEndoLocal_iff_homology]
  constructor
  · intro h
    have hn := h n
    exact isEndoLocal_of_iso hn
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso (LightCondMod.{0} R) n).app M)
  · intro hM k
    by_cases hk : k = n
    · subst hk
      exact isEndoLocal_of_iso hM
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso (LightCondMod.{0} R) k).app M).symm
    · have hz : IsZero ((DerivedCategory.homologyFunctor (LightCondMod.{0} R) k).obj
          ((DerivedCategory.singleFunctor (LightCondMod.{0} R) n).obj M)) := by
        rcases lt_or_gt_of_ne hk with hlt | hgt
        · exact DerivedCategory.isZero_of_isGE _ n k hlt
        · exact DerivedCategory.isZero_of_isLE _ n k hgt
      exact IsZero.isIso
        (DerivedCondensed.isZero_map_of_preservesZeroMorphisms (ihom P) hz)
        (DerivedCondensed.isZero_map_of_preservesZeroMorphisms (ihom P) hz) _

/-- Single-degree bridge for light solidity: `M[n]` is derived light solid iff `M` is light solid. -/
theorem isDerivedLightSolid_single_iff (M : LightCondMod.{0} R) (n : ℤ) :
    IsDerivedLightSolid ((DerivedCategory.singleFunctor (LightCondMod.{0} R) n).obj M) ↔
      IsLightSolid M :=
  isDerivedEndoLocal_single_iff (nullSeqSolidOp R) M n

/-- Helper: Yoneda criterion for isomorphism via bijectivity of postcomposition. -/
private lemma isIso_iff_postcomp_bijective {C : Type*} [Category* C] {X Y : C} (g : X ⟶ Y) :
    IsIso g ↔ ∀ Z : C, Function.Bijective (fun f : Z ⟶ X => f ≫ g) := by
  constructor
  · intro hg Z
    refine ⟨fun f₁ f₂ h => (cancel_mono g).mp h, fun u => ⟨u ≫ inv g, by simp⟩⟩
  · intro hbij
    obtain ⟨h, hh⟩ := (hbij Y).2 (𝟙 Y)
    dsimp only at hh
    refine ⟨⟨h, ?_, hh⟩⟩
    apply (hbij X).1
    dsimp only
    rw [Category.assoc, hh, Category.comp_id, Category.id_comp]

/-- Yoneda / tensor-hom characterization of derived `φ`-locality for any flat, internally
projective `P : LightCondMod.{0} R`:
`IsDerivedEndoLocal φ K` iff precomposition with `P ⊗^L L → P ⊗^L L` (induced by `φ`) is
bijective on `Hom_D(P ⊗^L L, K)` for every `L : DerivedCategory (LightCondMod.{0} R)`. -/
theorem isDerivedEndoLocal_iff_hom_bijective
    {P : LightCondMod.{0} R} [InternallyProjective P] [PreservesFiniteLimits (tensorLeft P)]
    (φ : P ⟶ P) (K : DerivedCategory (LightCondMod.{0} R)) :
    IsDerivedEndoLocal φ K ↔
      ∀ L : DerivedCategory (LightCondMod.{0} R),
        Function.Bijective
          (fun f : (tensorLeft P).mapDerivedCategory.obj L ⟶ K =>
            ((tensoringLeft (LightCondMod.{0} R)).map φ).mapDerivedCategory.app L ≫ f) := by
  unfold IsDerivedEndoLocal
  rw [isIso_iff_postcomp_bijective]
  constructor
  · intro h L
    let e := (derivedTensorInternalHomAdjunction P).homEquiv L K
    have hcomm : (fun u => u ≫ (derivedInternalHomPre φ).app K) ∘ e =
        e ∘ (fun f => ((tensoringLeft (LightCondMod.{0} R)).map φ).mapDerivedCategory.app L ≫ f) := by
      ext f
      exact (derivedTensorInternalHomAdjunction_pre_mate φ L K f).symm
    have hcomp : Function.Bijective
        (e ∘ (fun f => ((tensoringLeft (LightCondMod.{0} R)).map φ).mapDerivedCategory.app L ≫ f)) := by
      rw [← hcomm]
      exact (h L).comp e.bijective
    exact (Function.Bijective.of_comp_iff' e.bijective _).mp hcomp
  · intro h L
    let e := (derivedTensorInternalHomAdjunction P).homEquiv L K
    have hcomm : (fun u => u ≫ (derivedInternalHomPre φ).app K) ∘ e =
        e ∘ (fun f => ((tensoringLeft (LightCondMod.{0} R)).map φ).mapDerivedCategory.app L ≫ f) := by
      ext f
      exact (derivedTensorInternalHomAdjunction_pre_mate φ L K f).symm
    have hcomp : Function.Bijective ((fun u => u ≫ (derivedInternalHomPre φ).app K) ∘ e) := by
      rw [hcomm]
      exact e.bijective.comp (h L)
    exact (Function.Bijective.of_comp_iff _ e.bijective).mp hcomp

/-- Truncation closure for derived `φ`-locality: `truncLE n K` and `truncGE n K` remain derived
`φ`-local whenever `K` is derived `φ`-local. -/
theorem isDerivedEndoLocal_truncLE_and_truncGE
    {P : LightCondMod.{0} R} [InternallyProjective P] (φ : P ⟶ P)
    (K : DerivedCategory (LightCondMod.{0} R)) (hK : IsDerivedEndoLocal φ K) (n : ℤ) :
    IsDerivedEndoLocal φ ((DerivedCategory.TStructure.t.truncLE n).obj K) ∧
    IsDerivedEndoLocal φ ((DerivedCategory.TStructure.t.truncGE n).obj K) := by
  have hKh := (isDerivedEndoLocal_iff_homology φ K).1 hK
  constructor
  · rw [isDerivedEndoLocal_iff_homology]
    intro k
    by_cases hk : k ≤ n
    · have : IsIso ((DerivedCategory.homologyFunctor (LightCondMod.{0} R) k).map
          ((DerivedCategory.TStructure.t.truncLEι n).app K)) :=
        DerivedCondensed.isIso_homologyFunctor_map_truncLEι_app K n k hk
      exact isEndoLocal_of_iso (hKh k)
        (asIso ((DerivedCategory.homologyFunctor (LightCondMod.{0} R) k).map
          ((DerivedCategory.TStructure.t.truncLEι n).app K))).symm
    · have hz : IsZero ((DerivedCategory.homologyFunctor (LightCondMod.{0} R) k).obj
          ((DerivedCategory.TStructure.t.truncLE n).obj K)) :=
        DerivedCategory.isZero_of_isLE _ n k (by omega)
      exact IsZero.isIso
        (DerivedCondensed.isZero_map_of_preservesZeroMorphisms (ihom P) hz)
        (DerivedCondensed.isZero_map_of_preservesZeroMorphisms (ihom P) hz) _
  · rw [isDerivedEndoLocal_iff_homology]
    intro k
    by_cases hk : n ≤ k
    · have : IsIso ((DerivedCategory.homologyFunctor (LightCondMod.{0} R) k).map
          ((DerivedCategory.TStructure.t.truncGEπ n).app K)) :=
        DerivedCondensed.isIso_homologyFunctor_map_truncGEπ_app K n k hk
      exact isEndoLocal_of_iso (hKh k)
        (asIso ((DerivedCategory.homologyFunctor (LightCondMod.{0} R) k).map
          ((DerivedCategory.TStructure.t.truncGEπ n).app K)))
    · have hz : IsZero ((DerivedCategory.homologyFunctor (LightCondMod.{0} R) k).obj
          ((DerivedCategory.TStructure.t.truncGE n).obj K)) :=
        DerivedCategory.isZero_of_isGE _ n k (by omega)
      exact IsZero.isIso
        (DerivedCondensed.isZero_map_of_preservesZeroMorphisms (ihom P) hz)
        (DerivedCondensed.isZero_map_of_preservesZeroMorphisms (ihom P) hz) _

/-- Fundamental 5-Way TFAE for derived light solidity in the unbounded derived category
`DerivedCategory (LightCondMod.{0} R)` (Clausen–Scholze, *Analytic Stacks* Lecture 5):
for every unbounded complex `K : DerivedCategory (LightCondMod.{0} R)`, the following are
equivalent:
1. `IsDerivedLightSolid K` (`1 - shift_P` is an iso on `R ihom(P_R, K)`),
2. Every cohomology module `H^n(K)` is light solid,
3. For every complex `L : D(LightCondMod R)`, precomposition with `(1 - shift_P) ⊗^L L` is
   bijective on `Hom_D(P_R ⊗^L L, K)`,
4. Every shifted single-degree cohomology complex `(H^n(K))[0]` is derived light solid,
5. Every canonical truncation `truncLE n K` and `truncGE n K` is derived light solid. -/
theorem isDerivedLightSolid_tfae (K : DerivedCategory (LightCondMod.{0} R)) :
    List.TFAE
      [ IsDerivedLightSolid K,
        ∀ n : ℤ, IsLightSolid ((DerivedCategory.homologyFunctor (LightCondMod.{0} R) n).obj K),
        ∀ L : DerivedCategory (LightCondMod.{0} R),
          Function.Bijective
            (fun f : (tensorLeft (nullSeqQuotientMod R)).mapDerivedCategory.obj L ⟶ K =>
              ((tensoringLeft (LightCondMod.{0} R)).map (nullSeqSolidOp R)).mapDerivedCategory.app L ≫ f),
        ∀ n : ℤ, IsDerivedLightSolid
          ((DerivedCategory.singleFunctor (LightCondMod.{0} R) 0).obj
            ((DerivedCategory.homologyFunctor (LightCondMod.{0} R) n).obj K)),
        ∀ n : ℤ,
          IsDerivedLightSolid ((DerivedCategory.TStructure.t.truncLE n).obj K) ∧
          IsDerivedLightSolid ((DerivedCategory.TStructure.t.truncGE n).obj K) ] := by
  tfae_have 1 ↔ 2 := isDerivedLightSolid_iff_homology K
  tfae_have 1 ↔ 3 := isDerivedEndoLocal_iff_hom_bijective (nullSeqSolidOp R) K
  tfae_have 2 ↔ 4 := by
    constructor <;> intro h n
    · exact (isDerivedLightSolid_single_iff _ 0).2 (h n)
    · exact (isDerivedLightSolid_single_iff _ 0).1 (h n)
  tfae_have 1 → 5 := fun hK n => isDerivedEndoLocal_truncLE_and_truncGE (nullSeqSolidOp R) K hK n
  tfae_have 5 → 1 := by
    intro hT
    have hle : (derivedLightSolidProperty R) ((DerivedCategory.TStructure.t.truncLE 0).obj K) :=
      (hT 0).1
    have hge : (derivedLightSolidProperty R) ((DerivedCategory.TStructure.t.truncGE 1).obj K) :=
      (hT 1).2
    have hdist := DerivedCategory.TStructure.t.triangleLEGE_distinguished 0 1 rfl K
    obtain ⟨Y, hY, ⟨e⟩⟩ :=
      (derivedLightSolidProperty R).ext_of_isTriangulatedClosed₂' _ hdist hle hge
    exact (derivedLightSolidProperty R).prop_of_iso e.symm hY
  tfae_finish

end CohomologyAndYonedaCharacterizations

section AbelianConsequencesAndLimits

variable {R : Type} [CommRing R]

/-- Short exact 2-out-of-3 closure for `φ`-local modules (for any internally projective `P`):
given a short exact sequence `0 → X₁ → X₂ → X₃ → 0` in `LightCondMod.{0} R`, if any two of
`X₁, X₂, X₃` are `φ`-local, so is the third! -/
theorem isEndoLocal_shortExact_two_of_three
    {P : LightCondMod.{0} R} [InternallyProjective P] (φ : P ⟶ P)
    (S : ShortComplex (LightCondMod.{0} R)) (hS : S.ShortExact) :
    (IsEndoLocal φ S.X₁ → IsEndoLocal φ S.X₃ → IsEndoLocal φ S.X₂) ∧
    (IsEndoLocal φ S.X₁ → IsEndoLocal φ S.X₂ → IsEndoLocal φ S.X₃) ∧
    (IsEndoLocal φ S.X₂ → IsEndoLocal φ S.X₃ → IsEndoLocal φ S.X₁) := by
  let : HasDerivedCategory (LightCondMod.{0} R) := HasDerivedCategory.standard (LightCondMod.{0} R)
  have hdist := hS.singleTriangle_distinguished
  have h12 : ∀ (M : LightCondMod.{0} R),
      IsEndoLocal φ M ↔ (derivedEndoLocalProperty φ)
        ((DerivedCategory.singleFunctor (LightCondMod.{0} R) 0).obj M) :=
    fun M => (isDerivedEndoLocal_single_iff φ M 0).symm
  refine ⟨fun h1 h3 => ?_, fun h1 h2 => ?_, fun h2 h3 => ?_⟩
  · obtain ⟨Y, hY, ⟨e⟩⟩ := (derivedEndoLocalProperty φ).ext_of_isTriangulatedClosed₂' _ hdist
      ((h12 S.X₁).1 h1) ((h12 S.X₃).1 h3)
    exact (h12 S.X₂).2 ((derivedEndoLocalProperty φ).prop_of_iso e.symm hY)
  · obtain ⟨Y, hY, ⟨e⟩⟩ := (derivedEndoLocalProperty φ).ext_of_isTriangulatedClosed₃' _ hdist
      ((h12 S.X₁).1 h1) ((h12 S.X₂).1 h2)
    exact (h12 S.X₃).2 ((derivedEndoLocalProperty φ).prop_of_iso e.symm hY)
  · obtain ⟨Y, hY, ⟨e⟩⟩ := (derivedEndoLocalProperty φ).ext_of_isTriangulatedClosed₁' _ hdist
      ((h12 S.X₂).1 h2) ((h12 S.X₃).1 h3)
    exact (h12 S.X₁).2 ((derivedEndoLocalProperty φ).prop_of_iso e.symm hY)

/-- Short exact 2-out-of-3 closure for light solid modules in `LightCondMod.{0} R`. -/
theorem isLightSolid_shortExact_two_of_three
    (S : ShortComplex (LightCondMod.{0} R)) (hS : S.ShortExact) :
    (IsLightSolid S.X₁ → IsLightSolid S.X₃ → IsLightSolid S.X₂) ∧
    (IsLightSolid S.X₁ → IsLightSolid S.X₂ → IsLightSolid S.X₃) ∧
    (IsLightSolid S.X₂ → IsLightSolid S.X₃ → IsLightSolid S.X₁) :=
  isEndoLocal_shortExact_two_of_three (nullSeqSolidOp R) S hS

/-- Higher `Ext^n` bijection for light solid modules: if `M : LightCondMod.{0} R` is light solid,
then for EVERY `A : LightCondMod.{0} R` and EVERY `n : ℕ`, `1 - shift_P` induces a bijection on
`Ext.{0} (nullSeqQuotientMod R ⊗ A) M n`. -/
theorem isLightSolid_ext_bijective {M : LightCondMod.{0} R} (hM : IsLightSolid M)
    (A : LightCondMod.{0} R) (n : ℕ) :
    Function.Bijective (fun e : Ext.{0} (nullSeqQuotientMod R ⊗ A) M n =>
      (Ext.mk₀ (nullSeqSolidOp R ▷ A)).comp e (zero_add n)) :=
  ext_precomp_bijective_of_isEndoLocal hM A n

/-- Specialized higher `Ext^n` bijection on every light profinite test object `S`:
if `M` is light solid, then `1 - shift_P` induces a bijection on `Ext^n(P_R ⊗ R[S], M)` for all
`S : LightProfinite.{0}` and all `n : ℕ`. -/
theorem isLightSolid_ext_profinite_bijective {M : LightCondMod.{0} R} (hM : IsLightSolid M)
    (S : LightProfinite.{0}) (n : ℕ) :
    Function.Bijective
      (fun e : Ext.{0} (nullSeqQuotientMod R ⊗ (LightCondensed.free R).obj S.toCondensed) M n =>
        (Ext.mk₀ (nullSeqSolidOp R ▷ (LightCondensed.free R).obj S.toCondensed)).comp e
          (zero_add n)) :=
  isLightSolid_ext_bijective hM ((LightCondensed.free R).obj S.toCondensed) n

/-- General small-limit stability: for ANY small diagram `F : J ⥤ LightCondMod.{0} R` and ANY
`φ : P ⟶ P`, if `F.obj j` is `φ`-local for every `j : J`, then `limit F` is `φ`-local! -/
theorem isEndoLocal_limit {J : Type} [SmallCategory J] {P : LightCondMod.{0} R} (φ : P ⟶ P)
    (F : J ⥤ LightCondMod.{0} R) (hF : ∀ j : J, IsEndoLocal φ (F.obj j)) :
    IsEndoLocal φ (limit F) := by
  have : ∀ j : J, IsIso ((Functor.whiskerLeft F (MonoidalClosed.pre φ)).app j) := hF
  have : IsIso (Functor.whiskerLeft F (MonoidalClosed.pre φ)) := NatIso.isIso_of_isIso_app _
  let e : (ihom P).obj (limit F) ≅ limit (F ⋙ ihom P) := preservesLimitIso (ihom P) F
  have hsq : (MonoidalClosed.pre φ).app (limit F) ≫ e.hom =
      e.hom ≫ limMap (Functor.whiskerLeft F (MonoidalClosed.pre φ)) := by
    apply limit.hom_ext
    intro j
    dsimp only [e]
    rw [Category.assoc, preservesLimitIso_hom_π, Category.assoc, limMap_π]
    change (MonoidalClosed.pre φ).app (limit F) ≫ (ihom P).map (limit.π F j) =
      (preservesLimitIso (ihom P) F).hom ≫ limit.π (F ⋙ ihom P) j ≫ (MonoidalClosed.pre φ).app (F.obj j)
    rw [preservesLimitIso_hom_π_assoc, (MonoidalClosed.pre φ).naturality (limit.π F j)]
  have hEq : (MonoidalClosed.pre φ).app (limit F) =
      e.hom ≫ limMap (Functor.whiskerLeft F (MonoidalClosed.pre φ)) ≫ e.inv := by
    rw [← Category.assoc, ← hsq, Category.assoc, e.hom_inv_id, Category.comp_id]
  unfold IsEndoLocal
  rw [hEq]
  infer_instance

/-- Every small limit of light solid modules in `LightCondMod.{0} R` is light solid. -/
theorem isLightSolid_limit {J : Type} [SmallCategory J]
    (F : J ⥤ LightCondMod.{0} R) (hF : ∀ j : J, IsLightSolid (F.obj j)) :
    IsLightSolid (limit F) :=
  isEndoLocal_limit (nullSeqSolidOp R) F hF

/-- Every countable product `∏_ℕ M_k` of light solid modules in `LightCondMod.{0} R` is light
solid. -/
theorem isLightSolid_pi_nat (M : ℕ → LightCondMod.{0} R) (hM : ∀ k : ℕ, IsLightSolid (M k)) :
    IsLightSolid (∏ᶜ M) :=
  isLightSolid_limit (Discrete.functor M) (fun ⟨k⟩ => hM k)

end AbelianConsequencesAndLimits

section CountableDerivedProductClosure

variable {R : Type} [CommRing R]

/-- Evaluation at `k : ℕ` on `Discrete ℕ ⥤ LightCondMod.{0} R` is additive. -/
noncomputable instance evalNat_additive (k : ℕ) :
    ((evaluation (Discrete ℕ) (LightCondMod.{0} R)).obj ⟨k⟩).Additive := by
  have : PreservesBinaryBiproducts ((evaluation (Discrete ℕ) (LightCondMod.{0} R)).obj ⟨k⟩) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- Countable derived products preserve derived `φ`-locality in the unbounded derived category
`DerivedCategory (LightCondMod.{0} R)` (via `CountableAB4Star` exactness of countable products)! -/
theorem isDerivedEndoLocal_derivedCountableProd
    [HasDerivedCategory (Discrete ℕ ⥤ LightCondMod.{0} R)]
    [HasDerivedCategory (LightCondMod.{0} R)]
    {P : LightCondMod.{0} R} [InternallyProjective P] (φ : P ⟶ P)
    (K : DerivedCategory (Discrete ℕ ⥤ LightCondMod.{0} R))
    (hK : ∀ k : ℕ,
      IsDerivedEndoLocal φ
        (((evaluation (Discrete ℕ) (LightCondMod.{0} R)).obj ⟨k⟩).mapDerivedCategory.obj K)) :
    IsDerivedEndoLocal φ ((derivedCountableProd R).obj K) := by
  rw [isDerivedEndoLocal_iff_homology]
  intro n
  let hnIso := (derivedCountableProdHomologyIso R n).app K
  have hcoord : ∀ j : Discrete ℕ,
      IsEndoLocal φ (((DerivedCategory.homologyFunctor (Discrete ℕ ⥤ LightCondMod.{0} R) n).obj K).obj j) := by
    rintro ⟨k⟩
    have hkn : IsEndoLocal φ
        ((DerivedCategory.homologyFunctor (LightCondMod.{0} R) n).obj
          (((evaluation (Discrete ℕ) (LightCondMod.{0} R)).obj ⟨k⟩).mapDerivedCategory.obj K)) :=
      (isDerivedEndoLocal_iff_homology φ _).1 (hK k) n
    let evIso := (DerivedCondensed.mapDerivedCategoryHomologyIso
      ((evaluation (Discrete ℕ) (LightCondMod.{0} R)).obj ⟨k⟩) n).app K
    exact isEndoLocal_of_iso hkn evIso
  have hlim : IsEndoLocal φ
      (limit ((DerivedCategory.homologyFunctor (Discrete ℕ ⥤ LightCondMod.{0} R) n).obj K)) :=
    isEndoLocal_limit φ _ hcoord
  exact isEndoLocal_of_iso hlim hnIso.symm

/-- Countable derived products preserve **derived light solidity** in the unbounded derived
category `DerivedCategory (LightCondMod.{0} R)`! -/
theorem isDerivedLightSolid_derivedCountableProd
    [HasDerivedCategory (Discrete ℕ ⥤ LightCondMod.{0} R)]
    [HasDerivedCategory (LightCondMod.{0} R)]
    (K : DerivedCategory (Discrete ℕ ⥤ LightCondMod.{0} R))
    (hK : ∀ k : ℕ,
      IsDerivedLightSolid
        (((evaluation (Discrete ℕ) (LightCondMod.{0} R)).obj ⟨k⟩).mapDerivedCategory.obj K)) :
    IsDerivedLightSolid ((derivedCountableProd R).obj K) :=
  isDerivedEndoLocal_derivedCountableProd (nullSeqSolidOp R) K hK

end CountableDerivedProductClosure

end DerivedCondensed.Light
