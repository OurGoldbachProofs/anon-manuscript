import CondensedApex.Disjoint
import CondensedDeepExt.CrtDiagonal
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Adelic
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)

open CondensedDeepExt.Solid CondensedFrontier.Tensor
attribute [local instance] HasDerivedCategory.standard

abbrev integers := cZero ProfiniteIntegers
abbrev adeles := cZero FiniteAdeles

lemma perpendicular {Y : A} (hY : IsLightSolid Y)
    (u : Z ⟶ Y) (hu : IsIso (D₀ Y ◁ fromHeart.map u)) {W : DSolid}
    (hy : IsZero (D₀ Y ⊗ W)) : IsZero (D₀ (cZero Y) ⊗ W) := by
  let r := scalarRetract powerAdj baseIso _ hu
  have z := ((tensorLeft (NullSequenceAPI.RHom.obj (D₀ Y))).map_isZero hy).of_iso
    (α_ (NullSequenceAPI.RHom.obj (D₀ Y)) (D₀ Y) W)
  exact (retract_zero (r.map (tensorRight W)) z).of_iso
    ((nullHeart hY).symm ⊗ᵢ Iso.refl W)

variable {X Y : A}

lemma split_third {a : X ⟶ Y} (h : Mono a) (W : DSolid) (v : Z ⟶ Y)
    (hv : IsIso (W ◁ fromHeart.map v)) (hz : IsZero (W ⊗ D₀ X)) :
    IsIso (W ◁ fromHeart.map (v ≫ cokernel.π a)) := by
  let := (solidLeft W).shift
  have := (solidLeft W).triangulated
  have hs := short_quotient h
  have ht := (Lsolid ⋙ tensorLeft W).map_distinguished _ hs.singleTriangle_distinguished
  have : IsIso (W ◁ fromHeart.map (cokernel.π a)) :=
    (CategoryTheory.Pretriangulated.Triangle.isZero₁_iff_isIso₂ _ ht).mp hz
  rw [fromHeart.map_comp,whiskerLeft_comp]
  infer_instance

def placeMap (p : Nat.Primes) : ProfiniteIntegers ⟶ Adic p.val :=
  Crt.profiniteIso.hom ≫ Pi.π Crt.factors p

def placeIn (p : Nat.Primes) : Adic p.val ⟶ ProfiniteIntegers :=
  Pi.lift (f := Crt.factors) (fun q => if h : p = q then eqToHom (congrArg Crt.factors h)
    else 0) ≫ Crt.profiniteIso.inv

lemma place_split (p : Nat.Primes) : placeIn p ≫ placeMap p = 𝟙 _ := by
  rw [placeMap,placeIn,Category.assoc,Iso.inv_hom_id_assoc,Pi.lift_comp_π]
  simp

lemma place_mono (p : Nat.Primes) : Mono (placeIn p) := mono_of_mono_fac (place_split p)

lemma diagonal_place (p : Nat.Primes) :
    diagonal factorialBase ≫ placeMap p = diagonal (fixedBase p.val) := by
  rw [placeMap,← Category.assoc,Crt.profiniteIso_diagonal,Crt.productDiagonal,Pi.lift_comp_π]

abbrev complement (p : Nat.Primes) := cokernel (placeIn p)

lemma place_iso (p : Nat.Primes) : IsIso (D₀ (Adic p.val) ◁ fromHeart.map (placeMap p)) := by
  have h : IsIso (D₀ (Adic p.val) ◁ fromHeart.map (diagonal factorialBase)) :=
    (covanish _ (diagonal_sequence factorial_lower)).mp
      (factorial_zero (w := fixedBase p.val) (fun _ => p.2.two_le))
  have g : IsIso (D₀ (Adic p.val) ◁ fromHeart.map (diagonal (fixedBase p.val))) :=
    (covanish _ (diagonal_sequence (w := fixedBase p.val) (fun _ => p.2.two_le))).mp
      (adic_zero p.2.two_le)
  rw [← diagonal_place,fromHeart.map_comp,whiskerLeft_comp] at g
  exact IsIso.of_isIso_comp_left (D₀ (Adic p.val) ◁ fromHeart.map (diagonal factorialBase)) _

theorem complement_zero (p : Nat.Primes) :
    IsZero (D₀ (Adic p.val) ⊗ D₀ (complement p)) := by
  apply (covanish _ (short_quotient (place_mono p))).mpr
  have := place_iso p
  have g : IsIso ((D₀ (Adic p.val) ◁ fromHeart.map (placeIn p)) ≫
      (D₀ (Adic p.val) ◁ fromHeart.map (placeMap p))) := by
    rw [← whiskerLeft_comp,← fromHeart.map_comp,place_split,fromHeart.map_id,whiskerLeft_id]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (D₀ (Adic p.val) ◁ fromHeart.map (placeMap p))

theorem null_complement (p : Nat.Primes) :
    IsZero (D₀ (Adic p.val) ⊗ D₀ (cZero (complement p))) := by
  have ha := completion_solid (w := fixedBase p.val) (fun _ => p.2.two_le)
  have hb := completion_solid factorial_lower
  have hc : IsLightSolid (complement p) :=
    (isLightSolid_shortExact_two_of_three _ (short_quotient (place_mono p))).2.1 ha hb
  have z := (complement_zero p).of_iso (β_ (D₀ (complement p)) _)
  have v : IsZero (D₀ AdelicQuotient ⊗ D₀ (complement p)) :=
    Local.quotient_vanish (short_quotient (place_mono p))
      ((factorial_zero (w := fixedBase p.val) (fun _ => p.2.two_le)).of_iso (β_ _ _))
      ((factorial_zero factorial_lower).of_iso (β_ _ _))
  have u := (covanish (D₀ (complement p)) (diagonal_sequence factorial_lower)).mp
    (v.of_iso (β_ _ _))
  exact (perpendicular hc _ (split_third (place_mono p) _
    (diagonal factorialBase) u z) z).of_iso (β_ _ _)

def integral_place (p : Nat.Primes) :
    D₀ integers ⊗ D₀ (Adic p.val) ≅ D₀ (integral p.val) :=
  β_ _ _ ≪≫ (killThird _ ((short_quotient (place_mono p)).map_of_exact Null)
    (null_complement p)).symm ≪≫ β_ _ _ ≪≫ integral_absorb p.2.two_le

end CondensedApex.Adelic
