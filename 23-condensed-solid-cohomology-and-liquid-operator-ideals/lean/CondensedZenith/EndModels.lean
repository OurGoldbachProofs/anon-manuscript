import CondensedZenith.EndVanishing
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedApex.Corona CondensedApex.Division CategoryTheory.Abelian
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
namespace CondensedZenith.Endomorphism
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] HasDerivedCategory.standard copies_limits copies_colimits power_add
variable {p : ℕ} {X Y : A}

local notation "U" => D₀ ProdZ
local notation "NQ" => cZero (corona p)
open CategoryTheory.Pretriangulated

theorem invert (hp : 2 ≤ p) {S : ShortComplex A} (h : S.ShortExact)
    (hx : IsLightSolid S.X₃) (hi : IsIso (p • 𝟙 S.X₃)) :
    IsIso (premap (fromHeart.map S.f) (D₀ (corona p))) := by
  have silent (n : ℤ) : Subsingleton (D₀ S.X₃ ⊗ U⟦-n⟧ ⟶ D₀ (corona p)) := by
    have := no_maps hx (null_solid hp) n
      (fun m _ => orthogonal (null_complete (quotient_complete hp)) hi m)
    let e := ((shiftFunctor DSolid (-n)).mapIso (reflectIso _ hx)).homCongr
      (reflectIso _ (null_solid hp))
    exact (((solidAdjunction _).homEquiv _ _).trans
      ((powerAdjoint hp S.X₃ n).trans e)).injective.subsingleton
  apply premap_test
  intro n
  let _ := (solidRight (U⟦-n⟧)).shift
  have := (solidRight (U⟦-n⟧)).triangulated
  let F := Lsolid ⋙ tensorRight (U⟦-n⟧)
  apply first_test _ (F.map_distinguished _ h.singleTriangle_distinguished) (silent n)
  let _ := (solidLeft (D₀ S.X₃)).shift
  let e : (D₀ S.X₃ ⊗ U⟦-n⟧)⟦(-1:ℤ)⟧ ≅ D₀ S.X₃ ⊗ U⟦-(n+1)⟧ :=
    (((tensorLeft (D₀ S.X₃)).commShiftIso (-1:ℤ)).app (U⟦-n⟧)).symm ≪≫
      (tensorLeft _).mapIso (((shiftFunctorAdd' DSolid (-n) (-1) (-(n+1)) (by omega)).app U).symm)
  exact ⟨fun _ _ => (e.homCongr (Iso.refl (D₀ (corona p)))).injective
    ((silent (n+1)).elim _ _)⟩

def series_model (hp : 2 ≤ p) : dual p (series p) ≅ D₀ NQ :=
  let s := (diagonal_sequence (w := fixedBase p) (fun _ => hp)).map_of_exact powerFunctor
  let h := invert hp s (isLightSolid_pi_nat _ fun _ => circle_solid (w := fixedBase p) (fun _ => hp))
    (functor_scalar powerFunctor p (local_circle_mul_iso p))
  @asIso _ _ _ _ _ h ≪≫ dualPower _ ≪≫ CondensedFrontier.Tensor.nullHeart (corona_solid hp)

def integral_model (hp : 2 ≤ p) : dual p (integral p) ≅ family (D₀ (corona p)) :=
  let s := (diagonal_sequence (w := fixedBase p) (fun _ => hp)).map_of_exact Null
  let h := invert hp s (isLightSolid_ihom _ _ (circle_solid (w := fixedBase p) (fun _ => hp)))
    (functor_scalar Null p (local_circle_mul_iso p))
  @asIso _ _ _ _ _ h ≪≫ changeInput (fromHeart.mapIso finiteUnit.symm) _

end CondensedZenith.Endomorphism
