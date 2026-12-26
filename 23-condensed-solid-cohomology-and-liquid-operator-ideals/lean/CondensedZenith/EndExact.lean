import CondensedZenith.EndModels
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
open CategoryTheory.Pretriangulated

abbrev restrictB (p : ℕ) := premap (fromHeart.map (ontoQ p)) (D₀ (corona p))

lemma lift_over {L : DSolid} (hp : 2 ≤ p) (x : L ⟶ dual p (series p))
    (h : x ≫ premap (fromHeart.map (embedding p)) (D₀ (corona p)) = 0) :
    ∃ y : L ⟶ dual p (corona p), x = y ≫ restrictB p := by
  obtain ⟨f,rfl⟩ := ((solidAdjunction _).homEquiv _ _).surjective x
  let _ := (solidRight L).shift
  have := (solidRight L).triangulated
  have hz := (tensorRight L).map_distinguished _ (triangle hp)
  erw [← premap_spec] at h
  have hk := ((solidAdjunction _).homEquiv L _).injective (h.trans (curry_zero _ _ _).symm)
  obtain ⟨g,hg⟩ := Triangle.yoneda_exact₂ _ hz f hk
  exact ⟨(solidAdjunction _).homEquiv _ _ g,(congrArg _ hg).trans (premap_spec _ _)⟩

lemma injective_zero (hp : 2 ≤ p) {L : DSolid} (e : L ≅ U)
    (x : L ⟶ dual p (corona p)) (h : x ≫ restrictB p = 0) : x = 0 := by
  have hs : Subsingleton ((D₀ (integral p) ⊗ L)⟦(1:ℤ)⟧ ⟶ D₀ (corona p)) := by
    let _ := (solidLeft (D₀ (integral p))).shift
    let u : (D₀ (integral p) ⊗ L)⟦(1:ℤ)⟧ ≅ D₀ (integral p) ⊗ U⟦-(-1:ℤ)⟧ :=
      (((tensorLeft (D₀ (integral p))).commShiftIso (1:ℤ)).app L).symm ≪≫
        (tensorLeft _).mapIso ((shiftFunctor DSolid (1:ℤ)).mapIso e)
    let a := (u.homCongr (Iso.refl (D₀ (corona p)))).trans
      (((solidAdjunction _).homEquiv _ _).trans ((Iso.refl _).homCongr (integral_model hp)))
    refine ⟨fun g k => a.injective ((sum_represented _ _).1 (funext fun i => ?_))⟩
    exact (off (corona_solid hp) (-1) (by decide)).elim _ _
  obtain ⟨f,rfl⟩ := ((solidAdjunction _).homEquiv _ _).surjective x
  let _ := (solidRight L).shift
  have := (solidRight L).triangulated
  have hz := (tensorRight L).map_distinguished _ (triangle hp)
  unfold restrictB at h
  erw [← premap_spec] at h
  have hk := ((solidAdjunction _).homEquiv L _).injective (h.trans (curry_zero _ _ _).symm)
  obtain ⟨g,hg⟩ := Triangle.yoneda_exact₃ _ hz f hk
  erw [hg,hs.elim g 0,comp_zero,curry_zero]

lemma injective (hp : 2 ≤ p) {L : DSolid} (e : L ≅ U) :
    Function.Injective (fun x : L ⟶ dual p (corona p) => x ≫ restrictB p) := by
  intro x y h
  apply sub_eq_zero.mp
  apply injective_zero hp e
  rw [Preadditive.sub_comp,sub_eq_zero]
  exact h

end CondensedZenith.Endomorphism
