import Mathlib.CategoryTheory.Filtered.Connected
import CondensedFrontier.Square
import CondensedFrontier.Corona
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Grid
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Tensor CondensedFrontier.Scale
attribute [local instance] HasDerivedCategory.standard IsFiltered.isConnected
variable {p : ℕ}

lemma mono_colimit {J : Type} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ A} {c : Cocone F} (hc : IsColimit c) {X : A}
    (f : c.pt ⟶ X) (h : ∀ j, Mono (c.ι.app j ≫ f)) : Mono f := by
  let d := c.extend f
  let t := (Functor.const J).obj X
  have : ∀ j, Mono (d.ι.app j) := h
  have := NatTrans.mono_of_mono_app d.ι
  have : Mono (colim.map d.ι) := colim.map_mono _
  let a := hc.coconePointUniqueUpToIso (colimit.isColimit F)
  let b := (colimit.isColimit t).coconePointUniqueUpToIso (isColimitConstCocone J X)
  have e : f = a.hom ≫ colim.map d.ι ≫ b.hom := by
    apply hc.hom_ext
    intro j
    rw [← Category.assoc,IsColimit.comp_coconePointUniqueUpToIso_hom]
    change _ = colimit.ι F j ≫ _ ≫ _
    rw [colimit.ι_map_assoc]
    change _ = _ ≫ (colimit.cocone t).ι.app j ≫ b.hom
    rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
    exact (Category.comp_id _).symm
  rw [e]
  infer_instance

abbrev inc (p : ℕ) : integral p ⟶ series p := embedding p
abbrev proj (p : ℕ) : series p ⟶ corona p := cokernel.π (includeSeq (Adic p))

lemma act_left {X Y W : A} (f : X ⟶ Y) :
    actPair f (𝟙 W) = (bilinear.flip.obj W).map f := by
  unfold actPair
  rw [fromHeart.map_id,tensorHom_id]
  rfl

lemma act_right {X Y W : A} (f : X ⟶ Y) :
    actPair (𝟙 W) f = (bilinear.obj W).map f := by
  unfold actPair
  rw [fromHeart.map_id,id_tensorHom]
  rfl

lemma grid_mono (hp : Nat.Prime p) (a b : ℕ → ℕ) :
    Mono (actPair (dilate p a) (dilate p b)) := by
  have := encode_iso hp
  constructor
  intro T u v h
  apply (cancel_mono (encode hp)).mp
  apply Pi.hom_ext
  intro n
  obtain ⟨i,j,rfl⟩ : ∃ i j, Nat.pair i j = n := ⟨_,_,Nat.pair_unpair _⟩
  change _ ≫ coord _ _ = _ ≫ coord _ _
  rw [Category.assoc,Category.assoc,encode_proj]
  apply Scale.regular hp.two_le T (a i + b j)
  have he := congrArg (· ≫ entry p i j ≫ (adic_pair hp).hom) h
  simp only [Category.assoc,entry,← Category.assoc (actPair _ _) (actPair _ _),
    actPair_comp,dilate_coord,actPair_scale,Preadditive.nsmul_comp,Preadditive.comp_nsmul] at he
  rw [pow_add]
  exact he

lemma dilate_zero (p : ℕ) : dilate p (fun _ => 0) = 𝟙 _ := by
  apply Pi.hom_ext
  intro i
  change _ ≫ coord _ i = _ ≫ coord _ i
  rw [dilate_coord,pow_zero,one_smul,Category.id_comp]

def alongRows (hp : Nat.Prime p) :
    IsColimit ((bilinear.flip.obj (series p)).mapCocone (Scale.cone hp.two_le)) := by
  have := series_flat hp
  have := coeff_preserves (J := Weight) (series p)
  have := preservesColimitsOfShape_of_natIso (J := Weight) (exchange (series p)).symm
  exact isColimitOfPreserves _ (Scale.union hp.two_le)

def alongCols (hp : Nat.Prime p) :
    IsColimit ((bilinear.obj (series p)).mapCocone (Scale.cone hp.two_le)) := by
  have := series_flat hp
  have := coeff_preserves (J := Weight) (series p)
  exact isColimitOfPreserves (Solid.coeff (D₀ (series p)) 0) (Scale.union hp.two_le)

theorem row_mono (hp : Nat.Prime p) :
    Mono (actPair (inc p) (𝟙 (series p))) := by
  apply mono_colimit (alongRows hp)
  intro a
  change Mono ((bilinear.flip.obj (series p)).map (leg hp.two_le a) ≫ _)
  have e : leg hp.two_le a ≫ inc p = dilate p a.val := leg_spec _ _
  rw [← act_left,actPair_comp,e,Category.id_comp,← dilate_zero]
  exact grid_mono hp _ _

theorem col_mono (hp : Nat.Prime p) :
    Mono (actPair (𝟙 (series p)) (inc p)) := by
  apply mono_colimit (alongCols hp)
  intro a
  change Mono ((bilinear.obj (series p)).map (leg hp.two_le a) ≫ _)
  have e : leg hp.two_le a ≫ inc p = dilate p a.val := leg_spec _ _
  rw [← act_right,actPair_comp,e,Category.id_comp,← dilate_zero]
  exact grid_mono hp _ _

end CondensedApex.Grid
