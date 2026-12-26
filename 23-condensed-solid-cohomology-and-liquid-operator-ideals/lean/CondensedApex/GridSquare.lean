import CondensedApex.GridMono
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Grid
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Tensor CondensedFrontier.Scale
attribute [local instance] HasDerivedCategory.standard
variable {p : ℕ}

lemma tensor_leg (hp : Nat.Prime p) (a b : Weight) :
    (Iterated.pair bilinear (Scale.cone hp.two_le)).ι.app (a,b) =
      actPair (leg hp.two_le a) (leg hp.two_le b) := by
  rw [actPair,MonoidalCategory.tensorHom_def,total.map_comp]
  rfl

theorem square_inclusion (hp : Nat.Prime p) :
    actPair (inc p) (inc p) ≫ encode hp = (square_zero hp).hom ≫ inc p := by
  apply (tensorColimit hp).hom_ext
  rintro ⟨a,b⟩
  have e (a : Weight) : leg hp.two_le a ≫ inc p = dilate p a.val := leg_spec _ _
  have h : actPair (leg hp.two_le a) (leg hp.two_le b) ≫ (square_zero hp).hom =
      encode hp ≫ leg hp.two_le (box a b) := by
    exact (congrArg (· ≫ (square_zero hp).hom) (tensor_leg hp a b).symm).trans <| (tensorColimit hp).comp_coconePointsIsoOfNatIso_hom
      (gridUnion hp.two_le) (shapeIso hp) (a,b)
  erw [tensor_leg hp a b]
  change actPair (leg hp.two_le a) (leg hp.two_le b) ≫ actPair (inc p) (inc p) ≫
    encode hp = actPair (leg hp.two_le a) (leg hp.two_le b) ≫ (square_zero hp).hom ≫ inc p
  rw [← Category.assoc _ (square_zero hp).hom,h,← Category.assoc,actPair_comp,e,e,
    Category.assoc (encode hp),e]
  apply Pi.hom_ext
  intro n
  obtain ⟨i,j,rfl⟩ : ∃ i j, Nat.pair i j = n := ⟨_,_,Nat.pair_unpair _⟩
  change _ ≫ coord _ _ = _ ≫ coord _ _
  rw [Category.assoc,encode_proj,← Category.assoc,entry,actPair_comp,dilate_coord,
    dilate_coord,actPair_scale,Preadditive.nsmul_comp,Category.assoc (encode hp),
    dilate_coord,box_val,pow_add,Preadditive.comp_nsmul,encode_proj]
  rfl

theorem square_mono (hp : Nat.Prime p) : Mono (actPair (inc p) (inc p)) := by
  have : Mono (inc p) := embedding_mono hp.two_le
  exact mono_of_mono_fac (square_inclusion hp)

theorem inside (hp : Nat.Prime p) : Mono (actPair (𝟙 (integral p)) (inc p)) := by
  have := square_mono hp
  exact mono_of_mono_fac
    (by rw [actPair_comp,Category.id_comp,Category.comp_id] :
      actPair (𝟙 (integral p)) (inc p) ≫ actPair (inc p) (𝟙 (series p)) =
        actPair (inc p) (inc p))

end CondensedApex.Grid
