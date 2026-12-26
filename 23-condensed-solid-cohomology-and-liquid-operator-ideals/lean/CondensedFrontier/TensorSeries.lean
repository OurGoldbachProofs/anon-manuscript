import CondensedFrontier.TensorField

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory DerivedCategory
open DerivedCondensed.Light SolidDerivedAPI NullSequenceAPI
open LiquidNullSequence CondensedDeep CondensedDeepExt CondensedDeepExt.Solid
namespace CondensedFrontier.Tensor
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
variable [HasDerivedCategory LightCondAb]

variable {p q : ℕ}

def seriesMap (p : ℕ) (hp : 2 ≤ p) : (Solid.coeff (D₀ (Adic p)) 0).obj ProdZ ⟶ series p :=
  assemble fun i => (Solid.coeff (D₀ (Adic p)) 0).map (prodπ i) ≫
    (scalarIso _ (completion_solid (w := fixedBase p) (fun _ => hp))).hom

theorem series_iso (hp : 2 ≤ p) : IsIso (seriesMap p hp) := by
  let F := Solid.coeff (D₀ (Adic p)) 0
  let e := scalarIso _ (completion_solid (w := fixedBase p) (fun _ => hp))
  apply (isIso_iff_yoneda_map_bijective _).mpr
  intro T
  let v := projections T (Adic p)
  rw [← Function.Bijective.of_comp_iff' v.bijective]
  have he : v ∘ (fun f : T ⟶ F.obj ProdZ => f ≫ seriesMap p hp) = entries T e := by
    funext f i
    change (f ≫ seriesMap p hp) ≫ coord _ i = _
    rw [seriesMap,Category.assoc,assemble_coord,entries,reads,Category.assoc]
  rw [he]
  exact entries_bijective (presented_reads (radix_mono (w := fixedBase p) (fun _ => hp))) T e

def atHeart (W : DSolid) {Y : A} (hy : IsLightSolid Y)
    (off : ∀ j : ℤ, j ≠ 0 → IsZero ((homologyFunctor A j).obj (embedSolid.obj W)))
    (e : (homologyFunctor A 0).obj (embedSolid.obj W) ≅ Y) :
    W ≅ D₀ Y := by
  let V := embedSolid.obj W
  have : V.IsGE 0 := (isGE_iff _ _).mpr fun j hj => off j hj.ne
  have : V.IsLE 0 := (isLE_iff _ _).mpr fun j hj => off j hj.ne'
  let a := exists_iso_singleFunctor_obj_of_isGE_of_isLE V 0
  let b := a.choose_spec.some
  let c := (homologyFunctor A 0).mapIso b ≪≫
    (singleFunctorCompHomologyFunctorIso A 0).app a.choose
  exact (show W ≅ heart Y hy from (derivedLightSolidProperty ℤ).fullyFaithfulι.preimageIso
    (b ≪≫ (singleFunctor A 0).mapIso (c.symm ≪≫ e))) ≪≫ (reflectIso _ _).symm

def seriesTensor (hp : 2 ≤ p) :
    D₀ (Adic p) ⊗ D₀ ProdZ ≅ D₀ (series p) :=
  have := series_iso hp
  atHeart _ (series_solid hp)
    (fun _ hn => off_zero (completion_solid (w := fixedBase p) (fun _ => hp)) hn)
    (asIso (seriesMap p hp))

theorem series_cross (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) :
    IsZero (D₀ (series p) ⊗ D₀ (Adic q)) :=
  (disjoint_tensor (distinctPrimes hp hq h) (D₀ ProdZ)).of_iso
    ((seriesTensor hp.two_le).symm ⊗ᵢ Iso.refl _)

theorem cross_heart (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) :
    IsZero (C (integral p) (integral_solid hp.two_le) ⊗ Hp hq) ∧
    IsZero (C (series p) (series_solid hp.two_le) ⊗ Hp hq) :=
  ⟨(integral_cross hp hq h).of_iso ((reflectIso _ _).symm ⊗ᵢ (reflectIso _ _).symm),
    (series_cross hp hq h).of_iso ((reflectIso _ _).symm ⊗ᵢ (reflectIso _ _).symm)⟩

theorem local_heart (hp : Nat.Prime p) :
    Nonempty (C (integral p) (integral_solid hp.two_le) ⊗ Hp hp ≅
      C (integral p) (integral_solid hp.two_le)) ∧
    Nonempty (C (integral p) (integral_solid hp.two_le) ⊗ Kp hp ≅
      C (rational p) (rational_solid hp.two_le)) :=
  ⟨⟨asHeart _ _ _ (integral_absorb hp.two_le)⟩,⟨asHeart _ _ _ (integral_field hp.two_le)⟩⟩

end CondensedFrontier.Tensor
