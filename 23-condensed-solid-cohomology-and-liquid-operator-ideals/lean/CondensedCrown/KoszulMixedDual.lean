import CondensedCrown.KoszulRegular

/-! Duality of the infinite special fibre. Multiplication by p on the
sequence object and on its dual gives *different* cokernels. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier CondensedApex.Division
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
open CondensedZenith.Koszul
open CondensedApex.Corona
namespace CondensedCrown.Weierstrass
local notation "A" => LightCondAb
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts HasDerivedCategory.standard

open CategoryTheory.Pretriangulated
attribute [local instance] copies_limits copies_colimits power_add
variable {p : ℕ} {X Y : A}

/-- Apply an exact additive functor to a scalar presentation. -/
def scaled (F : A ⥤ A) [F.Additive] (p : ℕ) : ShortComplex A :=
  ShortComplex.mk (p • 𝟙 (F.obj (Adic p))) (F.map (cokernel.π (mulAdic p))) (by
    rw [← F.map_id,← F.map_nsmul,← F.map_comp,cokernel.condition,F.map_zero])

lemma scaled_exact (hp : 2 ≤ p) (F : A ⥤ A) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] : (scaled F p).ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_ ((short_quotient (adic_mono hp)).map_of_exact F)
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [scaled,mulAdic]) (by simp [scaled])

abbrev specialLine (p : ℕ) := productSpace (residue p)

lemma residue_solid (hp : 2 ≤ p) : IsLightSolid (residue p) :=
  isLightSolid_of_iso (disc_solid (ZMod p)) (residueIso hp).symm

def residue_internal (hp : 2 ≤ p) :
    (ihom (D₀ (residue p))).obj (target hp) ≅ (D₀ (residue p))⟦(-1:ℤ)⟧ :=
  scalar_duality (p := p) (q := cokernel.π (mulAdic p)) (w := cokernel.condition _)
    (short_quotient (adic_mono hp)) (completion_solid (w := fixedBase p) (fun _ => hp))
    (residue_solid hp) (dualAdic hp ≪≫ (reflectIso _ _).symm)

lemma line_exact (hp : 2 ≤ p) :
    (ShortComplex.mk (p • 𝟙 (series p)) (powerFunctor.map (cokernel.π (mulAdic p)))
      (scaled powerFunctor p).zero).ShortExact :=
  scaled_exact hp powerFunctor

def special_tensor (hp : 2 ≤ p) : D₀ (residue p) ⊗ D₀ ProdZ ≅ D₀ (specialLine p) := by
  let F := tensorRight (D₀ ProdZ)
  let _ := (solidRight (D₀ ProdZ)).shift
  have := (solidRight (D₀ ProdZ)).triangulated
  let T := scalarTriangle (p := p) (q := cokernel.π (mulAdic p))
    (w := cokernel.condition _) (short_quotient (adic_mono hp))
  let W := scalarTriangle (line_exact hp)
  have ht : T ∈ distTriang DSolid := scalar_distinguished _
  have hw : W ∈ distTriang DSolid := scalar_distinguished _
  let b := Tensor.seriesTensor hp
  have he : (F.mapTriangle.obj T).mor₁ ≫ b.hom = b.hom ≫ W.mor₁ := by
    change F.map (fromHeart.map (p • 𝟙 (Adic p))) ≫ b.hom =
      b.hom ≫ fromHeart.map (p • 𝟙 (series p))
    rw [fromHeart.map_nsmul,fromHeart.map_id,F.map_nsmul,F.map_id,fromHeart.map_nsmul,
      fromHeart.map_id,Preadditive.nsmul_comp,Preadditive.comp_nsmul,
      Category.id_comp,Category.comp_id]
  exact Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ (F.map_distinguished T ht) hw b b he)

def null_residue (hp : 2 ≤ p) : cZero (residue p) ≅ disc (Terms (ZMod p)) :=
  let e : disc (Terms (ZMod p)) ≅ cZero (disc (ZMod p)) :=
    @asIso _ _ _ _ _ (finite_iso (ZMod p))
  Null.mapIso (residueIso hp) ≪≫ e.symm

def line_internal (hp : 2 ≤ p) :
    (ihom (D₀ (specialLine p))).obj (target hp) ≅
      (D₀ (disc (Terms (ZMod p))))⟦(-1:ℤ)⟧ :=
  changeInput (special_tensor hp).symm _ ≪≫ reassocDual _ _ _ ≪≫
    (ihom (D₀ ProdZ)).mapIso (residue_internal hp) ≪≫ outputShift _ _ _ ≪≫
    (shiftFunctor DSolid (-1:ℤ)).mapIso
      (dualPower _ ≪≫ Tensor.nullHeart (residue_solid hp) ≪≫ fromHeart.mapIso (null_residue hp))

end CondensedCrown.Weierstrass
