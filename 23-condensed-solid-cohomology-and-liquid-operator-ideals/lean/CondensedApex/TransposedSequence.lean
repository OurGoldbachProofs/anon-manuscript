import CondensedApex.DualTest
import CondensedApex.Precompose
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Corona
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
attribute [local instance] HasDerivedCategory.standard
local notation "I" => (𝟙_ DSolid)
local notation "P₀" => LiquidNullSequence.Free Point
variable {p : ℕ} {X Y : A}

local notation "U" => D₀ ProdZ
open CategoryTheory.Pretriangulated
variable {M V W : DSolid}

lemma curry_zero (V W M : DSolid) :
    (solidAdjunction V).homEquiv W M 0 = 0 := by
  apply ((solidAdjunction V).homEquiv W M).symm.injective
  erw [Equiv.symm_apply_apply,Adjunction.homEquiv_counit,CategoryTheory.Functor.map_zero,zero_comp]

lemma pre_zero (V W M : DSolid) :
    premap (0 : V ⟶ W) M = 0 := by
  have e : (0 : V ⟶ W) ▷ (ihom W).obj M = 0 := (tensorRight _).map_zero _ _
  rw [premap,e,zero_comp,curry_zero]

variable (T : Triangle DSolid) (ht : T ∈ distTriang DSolid)

include ht in
lemma previous_zero (h : Tested (premap T.mor₁ M)) (n : ℤ)
    (u : T.obj₃⟦(-1:ℤ)⟧ ⊗ U⟦-n⟧ ⟶ M) :
    (T.invRotate.invRotate.mor₁ ▷ U⟦-n⟧) ≫ u = 0 := by
  have z : T.mor₁⟦(-1:ℤ)⟧' ≫ T.invRotate.invRotate.mor₁ = 0 := by
    change T.invRotate.mor₂⟦(-1:ℤ)⟧' ≫ (-(T.invRotate.mor₃⟦(-1:ℤ)⟧' ≫
      (shiftEquiv DSolid (1:ℤ)).unitIso.inv.app T.invRotate.obj₁)) = 0
    have k : T.invRotate.mor₂⟦(-1:ℤ)⟧' ≫ T.invRotate.mor₃⟦(-1:ℤ)⟧' = 0 := by
      rw [← CategoryTheory.Functor.map_comp,comp_distTriang_mor_zero₂₃ _ (inv_rot_of_distTriang T ht),
        CategoryTheory.Functor.map_zero]
    have zz {B C D E : DSolid} (f : B ⟶ C) (g : C ⟶ D) (l : D ⟶ E) (a : f ≫ g = 0) :
        f ≫ (-(g ≫ l)) = 0 := by rw [Preadditive.comp_neg,← Category.assoc,a,zero_comp,neg_zero]
    exact zz _ _ _ k
  apply pull_prev h n
  change (tensorRight _).map _ ≫ (tensorRight _).map _ ≫ u = _ ≫ 0
  erw [← Category.assoc,← CategoryTheory.Functor.map_comp,z,CategoryTheory.Functor.map_zero,zero_comp,comp_zero]

include ht in
lemma onto (h : Tested (premap T.mor₁ M)) (n : ℤ) :
    Function.Surjective (fun u : U⟦-n⟧ ⟶ (ihom T.obj₁).obj M =>
      u ≫ premap T.invRotate.mor₁ M) := by
  intro x
  obtain ⟨f,rfl⟩ := ((solidAdjunction _).homEquiv _ _).surjective x
  let _ := (solidRight (U⟦-n⟧)).shift
  have := (solidRight (U⟦-n⟧)).triangulated
  have hz := (tensorRight (U⟦-n⟧)).map_distinguished _
    (inv_rot_of_distTriang _ (inv_rot_of_distTriang T ht))
  obtain ⟨g,hg⟩ := Triangle.yoneda_exact₂ _ hz f (previous_zero T ht h n f)
  exact ⟨(solidAdjunction _).homEquiv _ _ g,(premap_spec _ _).symm.trans (congrArg _ hg.symm)⟩

include ht in
lemma delta_kernel {L : DSolid} (x : L ⟶ (ihom T.obj₁).obj M)
    (h : x ≫ premap T.invRotate.mor₁ M = 0) :
    ∃ y, x = y ≫ premap T.mor₁ M := by
  obtain ⟨f,rfl⟩ := ((solidAdjunction _).homEquiv _ _).surjective x
  let _ := (solidRight L).shift
  have := (solidRight L).triangulated
  have hz := (tensorRight L).map_distinguished _ (inv_rot_of_distTriang T ht)
  erw [← premap_spec] at h
  have h := ((solidAdjunction _).homEquiv L M).injective (h.trans (curry_zero _ _ _).symm)
  obtain ⟨g,hg⟩ := Triangle.yoneda_exact₂ _ hz f h
  exact ⟨(solidAdjunction _).homEquiv _ _ g,(congrArg _ hg).trans (premap_spec _ _)⟩

include ht in
lemma delta_relation (M : DSolid) : premap T.mor₁ M ≫ premap T.invRotate.mor₁ M = 0 := by
  have h : T.invRotate.mor₁ ≫ T.mor₁ = 0 := comp_distTriang_mor_zero₁₂ _ (inv_rot_of_distTriang T ht)
  erw [← pre_comp,h,pre_zero]

end CondensedApex.Corona
