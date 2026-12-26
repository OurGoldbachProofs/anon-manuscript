import CondensedFrontier.Sequence
import NullSequenceAPI

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory DerivedCategory
open DerivedCondensed.Light SolidDerivedAPI NullSequenceAPI
open LiquidNullSequence CondensedDeep CondensedDeepExt CondensedDeepExt.Solid
namespace CondensedFrontier.Tensor
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
section
variable {D : Type*} [Category* D] [MonoidalCategory D]
variable {B E U : D} {R : D ⥤ D}

lemma extendScalar (e : B ≅ 𝟙_ D) (f : B ⟶ E) (h : IsIso (E ◁ f))
    {W : D} (g : W ⊗ B ⟶ E) : ∃ k : W ⊗ E ⟶ E, (W ◁ f) ≫ k = g := by
  let t := (ρ_ W).inv ≫ W ◁ e.inv ≫ g
  refine ⟨(t ▷ E) ≫ inv (E ◁ f) ≫ E ◁ e.hom ≫ (ρ_ E).hom, ?_⟩
  rw [← Category.assoc, whisker_exchange,Category.assoc,IsIso.hom_inv_id_assoc,
    ← Category.assoc,← whisker_exchange,Category.assoc,rightUnitor_naturality]
  unfold t
  rw [← Category.assoc (ρ_ W).hom,Iso.hom_inv_id,Category.id_comp,
    ← Category.assoc,← whiskerLeft_comp,e.hom_inv_id,whiskerLeft_id,Category.id_comp]

def scalarRetract (adj : tensorLeft U ⊣ R) (e : B ≅ 𝟙_ D) (f : B ⟶ E)
    (h : IsIso (E ◁ f)) : Retract (R.obj E) (R.obj E ⊗ E) := by
  let X := R.obj E
  let u : X ⊗ B ≅ X := (Iso.refl _ ⊗ᵢ e) ≪≫ ρ_ X
  let g := (adj.homEquiv (X ⊗ B) E).symm u.hom
  let K := extendScalar e f h ((α_ U X B).hom ≫ g)
  let k := K.choose
  let a := (α_ U X E).inv ≫ k
  have ha : (tensorLeft U).map (X ◁ f) ≫ a = g := by
    change U ◁ X ◁ f ≫ (α_ U X E).inv ≫ k = _
    rw [← Category.assoc,associator_inv_naturality_right,Category.assoc,
      show (U ⊗ X) ◁ f ≫ k = _ from K.choose_spec,Iso.inv_hom_id_assoc]
  refine ⟨u.inv ≫ X ◁ f,adj.homEquiv _ E a,?_⟩
  rw [Category.assoc,← adj.homEquiv_naturality_left,ha]
  exact (congrArg (u.inv ≫ ·) ((adj.homEquiv _ _).apply_symm_apply _)).trans u.inv_hom_id

end

variable [HasDerivedCategory LightCondAb]
variable {p q : ℕ}

def powerAdj : tensorLeft (dPower ℕ) ⊣ RHom :=
  solidPowerAdjunction.ofNatIsoLeft (powerAction ℕ).symm

def nullHeart {Y : A} (hy : IsLightSolid Y) :
    RHom.obj (D₀ Y) ≅ D₀ (cZero Y) :=
  RHom.mapIso (reflectIso Y hy) ≪≫
    (show RHom.obj (heart Y hy) ≅ heart (cZero Y) (isLightSolid_ihom _ _ hy) from
      (derivedLightSolidProperty ℤ).fullyFaithfulι.preimageIso
        ((Null.mapDerivedCategorySingleFunctor 0).app Y)) ≪≫ (reflectIso _ _).symm

lemma retract_zero {B E : DSolid} (r : Retract B E) (z : IsZero E) : IsZero B := by
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← r.retract,z.eq_of_tgt r.i 0,zero_comp]

theorem scalar_disjoint (hp : 2 ≤ p) {W : DSolid} (h : IsZero (D₀ (Adic p) ⊗ W)) :
    IsZero (D₀ (integral p) ⊗ W) := by
  have hi := (covanish _ (diagonal_sequence (w := fixedBase p) (fun _ => hp))).mp
    (adic_zero hp)
  let r := scalarRetract powerAdj baseIso _ hi
  have hz := ((tensorLeft (RHom.obj (D₀ (Adic p)))).map_isZero h).of_iso
    (α_ (RHom.obj (D₀ (Adic p))) (D₀ (Adic p)) W)
  exact (retract_zero (r.map (tensorRight W)) hz).of_iso
    ((nullHeart (completion_solid (w := fixedBase p) (fun _ => hp))).symm ⊗ᵢ Iso.refl W)

theorem integral_cross (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) :
    IsZero (D₀ (integral p) ⊗ D₀ (Adic q)) :=
  scalar_disjoint hp.two_le (distinctPrimes hp hq h)

def integral_absorb (hp : 2 ≤ p) : D₀ (integral p) ⊗ D₀ (Adic p) ≅ D₀ (integral p) :=
  (killThird _ (diagonal_sequence (w := fixedBase p) (fun _ => hp))
    (scalar_disjoint hp (adic_zero hp))).symm ≪≫ cancelUnit _

end CondensedFrontier.Tensor
