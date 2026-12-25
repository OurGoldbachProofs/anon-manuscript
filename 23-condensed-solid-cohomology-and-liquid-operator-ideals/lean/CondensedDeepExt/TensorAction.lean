import CondensedDeepExt.TensorRows

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory CategoryTheory.Pretriangulated
open DerivedCondensed.Light SolidDerivedAPI
open LiquidNullSequence CondensedDeep
namespace CondensedDeepExt.Solid
local notation "A" => LightCondAb
local notation "D" => DerivedCategory A
local notation "Z" => (𝟙_ LightCondAb)
variable [HasDerivedCategory LightCondAb]

local notation "U" => ProdZ
local notation "P" => dPower ℕ
local notation "s" => (singleFunctor A 0)
local notation "E" => embedSolid

abbrev D₀ (X : A) := fromHeart.obj X

def reflectIso (X : A) (h : IsLightSolid X) : D₀ X ≅ heart X h :=
  solidCounit.app (heart X h)

def baseIso : D₀ Z ≅ 𝟙_ DSolid :=
  (Lsolid.mapIso (show 𝟙_ D ≅ (singleFunctor A 0).obj Z from Functor.Monoidal.εIso q)).symm ≪≫
    (Functor.Monoidal.εIso Lsolid).symm

def powerIso : D₀ U ≅ P := solidCounit.app P

abbrev action (X : DSolid) := Lsolid ⋙ tensorLeft X ⋙ E
abbrev coeff (X : DSolid) (n : ℤ) := s ⋙ action X ⋙ homologyFunctor A n

def powerAdjust : tensorLeft (D₀ U) ≅ tensorLeft P :=
  (tensoringLeft DSolid).mapIso powerIso

def adjust (X : A) (h : IsLightSolid X) :
    (D₀ U ⊗ D₀ X) ≅ fromHeart.obj (U ⊗ X) :=
  powerAdjust.app _ ≪≫ (powerAction ℕ).app _ ≪≫
    Lsolid.mapIso ((tensorLeft U).mapDerivedCategory.mapIso
      (embedSolid.mapIso (reflectIso X h))) ≪≫
    Lsolid.mapIso (((tensorLeft U).mapDerivedCategorySingleFunctor 0).app X)

lemma adjust_natural {X Y : A} (hx : IsLightSolid X) (hy : IsLightSolid Y) (f : X ⟶ Y) :
    (D₀ U ◁ fromHeart.map f) ≫ (adjust Y hy).hom =
      (adjust X hx).hom ≫ fromHeart.map (U ◁ f) := by
  have he : embedSolid.map (fromHeart.map f) ≫ (embedSolid.mapIso (reflectIso Y hy)).hom =
      (embedSolid.mapIso (reflectIso X hx)).hom ≫ (singleFunctor A 0).map f := by
    let g : heart X hx ⟶ heart Y hy := ObjectProperty.homMk ((singleFunctor A 0).map f)
    have hh := congrArg embedSolid.map (solidCounit.hom.naturality g)
    rw [embedSolid.map_comp,embedSolid.map_comp] at hh
    exact hh
  have hm := ((tensorLeft U).mapDerivedCategorySingleFunctor 0).hom.naturality f
  dsimp only [adjust,Iso.trans_hom,Iso.app_hom,Functor.mapIso_hom]
  change (tensorLeft (D₀ U)).map (fromHeart.map f) ≫ _ = _
  erw [← Category.assoc,powerAdjust.hom.naturality,Category.assoc,
    ← Category.assoc ((tensorLeft P).map _),(powerAction ℕ).hom.naturality]
  simp only [Category.assoc]
  apply congrArg (powerAdjust.hom.app (D₀ X) ≫ ·)
  apply congrArg ((powerAction ℕ).hom.app (D₀ X) ≫ ·)
  let T := (tensorLeft U).mapDerivedCategory
  have hc := congrArg T.map he
  erw [T.map_comp,T.map_comp] at hc
  have hg := congrArg (fun a => a ≫ ((tensorLeft U).mapDerivedCategorySingleFunctor 0).hom.app Y) hc
  erw [Category.assoc,Category.assoc] at hg
  dsimp only [Functor.comp_map] at hm
  erw [hm] at hg
  have aux {a b c d e f' : D} (i : a ⟶ b) (j : b ⟶ c) (k : c ⟶ d) (l : a ⟶ e)
      (m : e ⟶ f') (n : f' ⟶ d) (h : i ≫ j ≫ k = l ≫ m ≫ n) :
      Lsolid.map i ≫ Lsolid.map j ≫ Lsolid.map k =
        Lsolid.map l ≫ Lsolid.map m ≫ Lsolid.map n := by
    simp only [← Lsolid.map_comp,h]
  exact aux _ _ _ _ _ _ hg

def degreeIso (X : A) (h : IsLightSolid X) :
    (coeff (D₀ U) 0).obj X ≅ (tensorLeft U ⋙ G 0).obj X :=
  (E ⋙ homologyFunctor A 0).mapIso (adjust X h)

theorem degree_reads : ReadsAll (coeff (D₀ U) 0) := by
  let e := degreeIso U (CondensedAnalytic.LiquidTheory.power_solid ℕ)
  let u := degreeIso Z DerivedCondensed.Examples.int_isLightSolid
  intro X
  have hn (g : X ⟶ (coeff (D₀ U) 0).obj U) (i : ℕ) :
      reads (tensorLeft U ⋙ G 0) X (g ≫ e.hom) i =
        reads (coeff (D₀ U) 0) X g i ≫ u.hom := by
    rw [reads,reads,Category.assoc,Category.assoc]
    apply congrArg (g ≫ ·)
    let F := E ⋙ homologyFunctor A 0
    have h := congrArg F.map (adjust_natural (CondensedAnalytic.LiquidTheory.power_solid ℕ)
      DerivedCondensed.Examples.int_isLightSolid (prodπ i))
    rw [F.map_comp,F.map_comp] at h
    exact h.symm
  constructor
  · intro a b hab
    apply (cancel_mono e.hom).mp
    apply (power_reads X).1
    funext j
    rw [hn,hn,hab]
  intro f
  obtain ⟨g,hg⟩ := (power_reads X).2 (fun j => f j ≫ u.hom)
  refine ⟨g ≫ e.inv,funext fun j => (cancel_mono u.hom).mp ?_⟩
  rw [← hn,Category.assoc,e.inv_hom_id,Category.comp_id,hg]

lemma off_zero {X : A} (hx : IsLightSolid X) {n : ℤ} (hn : n ≠ 0) :
    IsZero ((coeff (D₀ X) n).obj U) :=
  (solid_flat ℕ hx n hn).of_iso ((E ⋙ homologyFunctor A n).mapIso
    ((β_ (D₀ X) (D₀ U)) ≪≫ (powerIso ⊗ᵢ reflectIso X hx)))

def scalarIso (X : A) (h : IsLightSolid X) :
    (coeff (D₀ X) 0).obj Z ≅ X :=
  (E ⋙ homologyFunctor A 0).mapIso
    (((Iso.refl (D₀ X)) ⊗ᵢ baseIso) ≪≫ (ρ_ (D₀ X)) ≪≫ reflectIso X h) ≪≫
  (singleFunctorCompHomologyFunctorIso A 0).app X

end CondensedDeepExt.Solid
