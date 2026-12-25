import Mathlib.Condensed.Light.Sequence
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Light Null-Sequence Generator & Exactness of `ihom P` (`DerivedCondensed.Light.NullSeq`)

Constructs the canonical Clausen–Scholze null-sequence module
`P_R = coker(R[∞] → R[ℕ∪{∞}])` in `LightCondMod.{0} R`, proves that `P_R` is a retract of
the free module `R[ℕ∪{∞}]`, deduces `InternallyProjective P_R` directly from Mathlib's
`Mathlib.Condensed.Light.Sequence`, and proves that `ihom P` is an **exact functor** on
`LightCondMod.{0} R` for every internally projective object `P`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace DerivedCondensed.Light

open CategoryTheory Limits OnePoint LightProfinite LightCondensed MonoidalCategory MonoidalClosed
  Filter
open scoped Topology LightProfinite

section NullSequenceGenerator

/-- Pointwise shift on `OnePoint ℕ`: sends `n ↦ n + 1` and fixes `∞`. -/
def natUnionInftyShiftFun : ℕ∪{∞} → ℕ∪{∞}
  | ∞ => ∞
  | OnePoint.some n => OnePoint.some (n + 1)

/-- Continuity of the shift `n ↦ n + 1, ∞ ↦ ∞` on `ℕ∪{∞}`. -/
theorem continuous_natUnionInftyShiftFun : Continuous natUnionInftyShiftFun := by
  rw [LightProfinite.continuous_iff_convergent]
  have hid : Tendsto (fun n : ℕ => (n : ℕ∪{∞})) atTop (𝓝 (∞ : ℕ∪{∞})) :=
    (LightProfinite.continuous_iff_convergent (id : ℕ∪{∞} → ℕ∪{∞})).mp continuous_id
  exact hid.comp (tendsto_add_atTop_nat 1)

/-- The canonical shift endomorphism `S : ℕ∪{∞} ⟶ ℕ∪{∞}` in `LightProfinite`. -/
def natUnionInftyShift : ℕ∪{∞} ⟶ ℕ∪{∞} :=
  ConcreteCategory.ofHom ⟨natUnionInftyShiftFun, continuous_natUnionInftyShiftFun⟩

/-- The canonical inclusion of the limit point `∞` into `ℕ∪{∞}` in `LightProfinite`. -/
def ptToNatUnionInfty : LightProfinite.of PUnit ⟶ ℕ∪{∞} :=
  ConcreteCategory.ofHom ⟨fun _ => (∞ : ℕ∪{∞}), continuous_const⟩

/-- The unique projection `ℕ∪{∞} ⟶ *` in `LightProfinite`. -/
def natUnionInftyToPt : ℕ∪{∞} ⟶ LightProfinite.of PUnit :=
  ConcreteCategory.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩

@[simp]
theorem ptToNatUnionInfty_comp_natUnionInftyToPt :
    ptToNatUnionInfty ≫ natUnionInftyToPt = 𝟙 (LightProfinite.of PUnit) := by
  ext x

/-- The canonical shift endomorphism fixes `∞`. -/
theorem ptToNatUnionInfty_comp_shift :
    ptToNatUnionInfty ≫ natUnionInftyShift = ptToNatUnionInfty := by
  ext x
  rfl

/-- The free light condensed `R`-module on `ℕ∪{∞}`. -/
noncomputable abbrev freeNullSeqMod (R : Type) [CommRing R] : LightCondMod R :=
  (LightCondensed.free R).obj (ℕ∪{∞}).toCondensed

/-- Re-export of Mathlib's internal projectivity theorem for `R[ℕ∪{∞}]`. -/
instance internallyProjective_freeNullSeqMod (R : Type) [CommRing R] :
    InternallyProjective (freeNullSeqMod R) :=
  LightCondensed.internallyProjective_free_natUnionInfty R

/-- The lifted shift endomorphism on `R[ℕ∪{∞}]`. -/
noncomputable def freeNullSeqShift (R : Type) [CommRing R] :
    freeNullSeqMod R ⟶ freeNullSeqMod R :=
  (lightProfiniteToLightCondSet ⋙ LightCondensed.free R).map natUnionInftyShift

/-- The lifted inclusion `R[*] ⟶ R[ℕ∪{∞}]` in `LightCondMod R`. -/
noncomputable def freePtToNullSeq (R : Type) [CommRing R] :
    (LightCondensed.free R).obj (LightProfinite.of PUnit).toCondensed ⟶ freeNullSeqMod R :=
  (lightProfiniteToLightCondSet ⋙ LightCondensed.free R).map ptToNatUnionInfty

/-- The lifted projection `R[ℕ∪{∞}] ⟶ R[*]` in `LightCondMod R`. -/
noncomputable def freeNullSeqToPt (R : Type) [CommRing R] :
    freeNullSeqMod R ⟶ (LightCondensed.free R).obj (LightProfinite.of PUnit).toCondensed :=
  (lightProfiniteToLightCondSet ⋙ LightCondensed.free R).map natUnionInftyToPt

@[simp]
theorem freePtToNullSeq_comp_freeNullSeqToPt (R : Type) [CommRing R] :
    freePtToNullSeq R ≫ freeNullSeqToPt R =
      𝟙 ((LightCondensed.free R).obj (LightProfinite.of PUnit).toCondensed) := by
  unfold freePtToNullSeq freeNullSeqToPt
  rw [← Functor.map_comp, ptToNatUnionInfty_comp_natUnionInftyToPt,
    CategoryTheory.Functor.map_id]
  rfl

/-- Compatibility of `freePtToNullSeq` with `freeNullSeqShift`. -/
theorem freePtToNullSeq_comp_shift (R : Type) [CommRing R] :
    freePtToNullSeq R ≫ freeNullSeqShift R = freePtToNullSeq R := by
  unfold freePtToNullSeq freeNullSeqShift
  rw [← Functor.map_comp, ptToNatUnionInfty_comp_shift]

/-- The Clausen–Scholze light null-sequence generator `P_R = R[ℕ∪{∞}] / R[∞]`. -/
noncomputable abbrev nullSeqQuotientMod (R : Type) [CommRing R] : LightCondMod R :=
  cokernel (freePtToNullSeq R)

/-- Explicit retraction showing `P_R = R[ℕ∪{∞}] / R[∞]` is a direct summand of `R[ℕ∪{∞}]`. -/
noncomputable def nullSeqQuotientModRetract (R : Type) [CommRing R] :
    Retract (nullSeqQuotientMod R) (freeNullSeqMod R) where
  i := cokernel.desc (freePtToNullSeq R)
    (𝟙 (freeNullSeqMod R) - freeNullSeqToPt R ≫ freePtToNullSeq R) <| by
      rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
        freePtToNullSeq_comp_freeNullSeqToPt, Category.id_comp, sub_self]
  r := cokernel.π (freePtToNullSeq R)
  retract := by
    rw [← cancel_epi (cokernel.π (freePtToNullSeq R))]
    rw [← Category.assoc, cokernel.π_desc, Preadditive.sub_comp, Category.id_comp,
      Category.assoc, cokernel.condition, Limits.comp_zero, sub_zero, Category.comp_id]

/-- `P_R = R[ℕ∪{∞}] / R[∞]` is internally projective in `LightCondMod.{0} R` as a retract of
`R[ℕ∪{∞}]`. -/
instance internallyProjective_nullSeqQuotientMod (R : Type) [CommRing R] :
    InternallyProjective (nullSeqQuotientMod R) :=
  InternallyProjective.ofRetract (nullSeqQuotientModRetract R)

/-- The induced shift endomorphism `shift_P : P_R ⟶ P_R` on `P_R = R[ℕ∪{∞}] / R[∞]`. -/
noncomputable def nullSeqQuotientShift (R : Type) [CommRing R] :
    nullSeqQuotientMod R ⟶ nullSeqQuotientMod R :=
  cokernel.desc (freePtToNullSeq R) (freeNullSeqShift R ≫ cokernel.π (freePtToNullSeq R)) <| by
    rw [← Category.assoc, freePtToNullSeq_comp_shift, cokernel.condition]

/-- The Clausen–Scholze light solidification operator `1 - shift : P_R ⟶ P_R`. -/
noncomputable def nullSeqSolidOp (R : Type) [CommRing R] :
    nullSeqQuotientMod R ⟶ nullSeqQuotientMod R :=
  𝟙 (nullSeqQuotientMod R) - nullSeqQuotientShift R

/-- A light condensed `R`-module `M` is `φ`-local for an endomorphism `φ : P ⟶ P` if
precomposition with `φ` induces an isomorphism on `P ⟶[LightCondMod R] M`. -/
def IsEndoLocal {R : Type} [CommRing R] {P : LightCondMod R} (φ : P ⟶ P)
    (M : LightCondMod R) : Prop :=
  IsIso ((MonoidalClosed.pre φ).app M)

/-- A light condensed `R`-module `M` is **light solid** (Clausen–Scholze, *Analytic Stacks*
Lecture 5) if precomposition with `1 - shift : P_R ⟶ P_R` is an isomorphism on
`P_R ⟶[LightCondMod R] M`. -/
def IsLightSolid {R : Type} [CommRing R] (M : LightCondMod R) : Prop :=
  IsEndoLocal (nullSeqSolidOp R) M

/-- `φ`-locality is invariant under isomorphisms. -/
theorem isEndoLocal_of_iso {R : Type} [CommRing R] {P : LightCondMod R} {φ : P ⟶ P}
    {M N : LightCondMod R} (hM : IsEndoLocal φ M) (e : M ≅ N) : IsEndoLocal φ N := by
  unfold IsEndoLocal at hM ⊢
  have hcomm :
      (MonoidalClosed.pre φ).app M ≫ (ihom P).map e.hom =
        (ihom P).map e.hom ≫ (MonoidalClosed.pre φ).app N :=
    ((MonoidalClosed.pre φ).naturality e.hom).symm
  have hEq :
      (MonoidalClosed.pre φ).app N =
        (ihom P).map e.inv ≫ (MonoidalClosed.pre φ).app M ≫ (ihom P).map e.hom := by
    rw [hcomm, ← Category.assoc, ← CategoryTheory.Functor.map_comp, e.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  rw [hEq]
  have : IsIso ((MonoidalClosed.pre φ).app M) := hM
  infer_instance

/-- Light solidity is invariant under isomorphisms in `LightCondMod R`. -/
theorem isLightSolid_of_iso {R : Type} [CommRing R] {M N : LightCondMod R}
    (hM : IsLightSolid M) (e : M ≅ N) : IsLightSolid N :=
  isEndoLocal_of_iso hM e

end NullSequenceGenerator

section ExactInternalHom

variable {R : Type} [CommRing R]

/-- For every `P : LightCondMod.{0} R`, `ihom P` preserves finite limits (as a right adjoint). -/
noncomputable instance ihom_preservesFiniteLimits (P : LightCondMod.{0} R) :
    PreservesFiniteLimits (ihom P) :=
  inferInstance

/-- For every `P : LightCondMod.{0} R`, `ihom P` is an additive functor. -/
noncomputable instance ihom_additive (P : LightCondMod.{0} R) :
    (ihom P).Additive := by
  have : PreservesBinaryBiproducts (ihom P) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- For every internally projective `P : LightCondMod.{0} R`, `ihom P` preserves homology. -/
noncomputable instance ihom_preservesHomology (P : LightCondMod.{0} R) [InternallyProjective P] :
    (ihom P).PreservesHomology :=
  (ihom P).preservesHomology_of_preservesEpis_and_kernels

/-- For every internally projective `P : LightCondMod.{0} R`, `ihom P` is **exact**
(preserves finite colimits as well as finite limits). -/
noncomputable instance ihom_preservesFiniteColimits (P : LightCondMod.{0} R)
    [InternallyProjective P] :
    PreservesFiniteColimits (ihom P) :=
  (ihom P).preservesFiniteColimits_of_preservesHomology

end ExactInternalHom

end DerivedCondensed.Light
