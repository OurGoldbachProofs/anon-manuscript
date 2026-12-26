import CondensedApex.Coordinates
import CondensedApex.PointRange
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

variable {V W L M : DSolid}

lemma pre_comp (f : V ⟶ W) (g : W ⟶ L) (M : DSolid) :
    premap (f ≫ g) M = premap g M ≫ premap f M := by
  let u := (solidAdjunction L).counit.app M
  have e : (solidAdjunction L).homEquiv _ _ u = 𝟙 _ := by
    apply ((solidAdjunction L).homEquiv _ M).symm.injective
    erw [Equiv.symm_apply_apply,Adjunction.homEquiv_counit,CategoryTheory.Functor.map_id,Category.id_comp]
  have t := premap_spec (f ≫ g) u
  rw [e,Category.id_comp,comp_whiskerRight,Category.assoc,premap_spec,premap_spec,e,
    Category.id_comp] at t
  exact t.symm

lemma pre_iso (e : V ≅ W) (M : DSolid) : IsIso (premap e.hom M) := by
  have hid (X : DSolid) : premap (𝟙 X) M = 𝟙 _ := by
    apply ((solidAdjunction X).homEquiv _ M).symm.injective
    erw [premap,Equiv.symm_apply_apply,id_whiskerRight,Category.id_comp,
      Adjunction.homEquiv_counit,CategoryTheory.Functor.map_id,Category.id_comp]
  exact ⟨premap e.inv M,by rw [← pre_comp,Iso.inv_hom_id,hid],
    by rw [← pre_comp,Iso.hom_inv_id,hid]⟩

lemma pre_target (f : V ⟶ W) (g : L ⟶ M) :
    premap f L ≫ (ihom V).map g = (ihom W).map g ≫ premap f M := by
  have h (Y : DSolid) : (solidAdjunction Y).homEquiv _ _ ((solidAdjunction Y).counit.app L ≫ g)
      = (ihom Y).map g := by
    rw [Adjunction.homEquiv_naturality_right]
    have he : (solidAdjunction Y).homEquiv _ _ ((solidAdjunction Y).counit.app L) = 𝟙 _ := by
      apply ((solidAdjunction Y).homEquiv _ L).symm.injective
      erw [Equiv.symm_apply_apply,Adjunction.homEquiv_counit,CategoryTheory.Functor.map_id,Category.id_comp]
    rw [he,Category.id_comp]
  rw [← h W,← premap_spec]
  unfold premap
  rw [← Adjunction.homEquiv_naturality_right,Category.assoc]

lemma gen_iso (hp : 2 ≤ p) : IsIso (premap (fromHeart.map (generators p)) (D₀ (Adic p))) := by
  let a := Null.map (diagonal (fixedBase p))
  let h := completion_solid (w := fixedBase p) (fun _ => hp)
  let e := CondensedFrontier.Internal.restrict hp
    ((diagonal_sequence (w := fixedBase p) (fun _ => hp)).map_of_exact Null)
    (isLightSolid_ihom _ _ (circle_solid (w := fixedBase p) (fun _ => hp)))
    (functor_scalar Null _ (local_circle_mul_iso p))
  have : IsIso (premap (fromHeart.map a) (target hp)) := e.isIso_hom
  have : IsIso (premap (fromHeart.map a) (D₀ (Adic p)) ≫
      (ihom _).map (reflectIso _ h).hom) := by
    rw [pre_target]
    infer_instance
  have : IsIso (premap (fromHeart.map a) (D₀ (Adic p))) :=
    IsIso.of_isIso_comp_right _ ((ihom _).map (reflectIso _ h).hom)
  have t : IsIso (premap (fromHeart.map finiteUnit.hom) (D₀ (Adic p))) :=
    pre_iso (fromHeart.mapIso finiteUnit) _
  rw [generators,fromHeart.map_comp,pre_comp]
  change IsIso (premap (fromHeart.map a) _ ≫ premap (fromHeart.map finiteUnit.hom) _)
  infer_instance

def evaluate (p i : ℕ) : star (integral p) p ⟶ D₀ (Adic p) :=
  premap (fromHeart.map (unitAt p i)) _ ≫ takeUnit _

lemma evaluate_value (hp : 2 ≤ p) (f : integral p ⟶ Adic p) (i : ℕ) :
    value hp _ f ≫ evaluate p i = unitIso.inv ≫ fromHeart.map (unitAt p i ≫ f) := by
  rw [evaluate,← Category.assoc,← value_comp,value_apply,take_spec,
    ← Category.assoc (unitIso.inv ▷ I),rightUnitor_naturality,Category.assoc,
    ← Category.assoc (λ_ I).inv,← unitors_equal,Iso.inv_hom_id,Category.id_comp]

lemma evaluate_bijective (hp : 2 ≤ p) (V : DSolid) :
    Function.Bijective (fun u : V ⟶ star (integral p) p => fun i => u ≫ evaluate p i) := by
  let m := D₀ (Adic p)
  let u := premap (fromHeart.map (generators p)) m
  have hu : IsIso u := gen_iso hp
  let v := premap (fromHeart.map (atUnit.hom ≫ unitDiscrete.hom)) m ≫ takeUnit m
  have hv : IsIso v := by
    have : IsIso (premap (fromHeart.map (atUnit.hom ≫ unitDiscrete.hom)) m) :=
      pre_iso (fromHeart.mapIso (atUnit ≪≫ unitDiscrete)) _
    have := take_iso m
    unfold v
    infer_instance
  have a := (isIso_iff_yoneda_map_bijective _).mp hu V
  have b := (isIso_iff_yoneda_map_bijective _).mp hv V
  have hb := (Function.Bijective.piMap (fun _ : ℕ => b)).comp ((entry_bijective m V).comp a)
  convert hb using 1
  funext f i
  change f ≫ evaluate p i = ((f ≫ u) ≫ restrictEntry m i) ≫ v
  simp only [evaluate,unitAt,basis,fromHeart.map_comp,pre_comp,u,m,restrictEntry,v,Category.assoc]

end CondensedApex.Corona
