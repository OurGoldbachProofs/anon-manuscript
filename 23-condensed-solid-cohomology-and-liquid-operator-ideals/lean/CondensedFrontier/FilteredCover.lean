import CondensedFrontier.TensorSeries

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory DerivedCategory
open DerivedCondensed.Light SolidDerivedAPI NullSequenceAPI
open LiquidNullSequence CondensedDeep CondensedDeepExt CondensedDeepExt.Solid
namespace CondensedFrontier.Tensor
local notation "A" => LightCondAb
variable {J : Type} [SmallCategory J]

namespace Resolution
variable (F : J ⥤ A)

abbrev row (j : J) (z : Σ i : J, i ⟶ j) := F.obj z.1

/-- Free diagram on the object family underlying F. -/
abbrev cover : J ⥤ A where
  obj j := ∐ row F j
  map {j k} f := Sigma.desc (fun z => Sigma.ι (row F k) ⟨z.1,z.2 ≫ f⟩)
  map_id j := by
    apply Sigma.hom_ext
    rintro ⟨i,f⟩
    erw [Sigma.ι_comp_desc,Category.comp_id,Category.comp_id]
  map_comp f g := by
    apply Sigma.hom_ext
    rintro ⟨i,h⟩
    erw [Sigma.ι_comp_desc,Sigma.ι_comp_desc_assoc,Sigma.ι_comp_desc,Category.assoc]

def projection : cover F ⟶ F where
  app j := Sigma.desc (f := row F j) (fun z => F.map z.2)
  naturality j k f := by
    apply Sigma.hom_ext
    intro z
    dsimp only [cover]
    erw [Sigma.ι_comp_desc_assoc,Sigma.ι_comp_desc,Sigma.ι_comp_desc_assoc,F.map_comp]

def lift (j : J) : F.obj j ⟶ (cover F).obj j := Sigma.ι (row F j) ⟨j,𝟙 j⟩

lemma lift_proj (j : J) : lift F j ≫ (projection F).app j = 𝟙 _ := by
  dsimp only [lift,projection]
  erw [Sigma.ι_comp_desc,F.map_id]

lemma lift_map {i j : J} (f : i ⟶ j) :
    lift F i ≫ (cover F).map f = Sigma.ι (row F j) ⟨i,f⟩ := by
  dsimp only [lift,cover]
  erw [Sigma.ι_comp_desc,Category.id_comp]

abbrev augmentation : Cocone (cover F) where
  pt := ∐ F.obj
  ι :=
    { app := fun j => Sigma.desc (f := row F j) (fun z => Sigma.ι F.obj z.1)
      naturality := by
        intro j k f
        apply Sigma.hom_ext
        intro z
        dsimp only [cover,Functor.const_obj_map]
        erw [Sigma.ι_comp_desc_assoc,Sigma.ι_comp_desc,Category.comp_id,Sigma.ι_comp_desc] }

def augmentationColimit : IsColimit (augmentation F) where
  desc c := Sigma.desc (fun i => lift F i ≫ c.ι.app i)
  fac c j := by
    apply Sigma.hom_ext
    rintro ⟨i,f⟩
    dsimp only [augmentation]
    erw [Sigma.ι_comp_desc_assoc,Sigma.ι_comp_desc,← lift_map,Category.assoc,c.w]
  uniq c m hm := by
    apply Sigma.hom_ext
    intro i
    erw [Sigma.ι_comp_desc,← hm i,← Category.assoc]
    dsimp only [augmentation,lift]
    erw [Sigma.ι_comp_desc]

abbrev sequence : ShortComplex (J ⥤ A) := ShortComplex.mk _ _ (kernel.condition (projection F))

lemma exact : (sequence F).ShortExact := by
  have : ∀ j, Epi ((projection F).app j) := fun j =>
    epi_of_epi_fac (lift_proj F j)
  have := NatTrans.epi_of_epi_app (projection F)
  exact { exact := ShortComplex.exact_kernel _ }

lemma split (j : J) : IsSplitMono ((sequence F).f.app j) := by
  have h := (exact F).map_of_exact ((evaluation J A).obj j)
  exact (ShortComplex.Splitting.ofExactOfSection _ h.exact (lift F j)
    (lift_proj F j) h.mono_f).isSplitMono_f

end Resolution

end CondensedFrontier.Tensor

