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

lemma test_read (hp : 2 ≤ p) (n : ℤ) :
    Function.Bijective (fun u : U⟦-n⟧ ⟶ D₀ (series p) => fun i =>
      u ≫ fromHeart.map (coord (Adic p) i)) := by
  let e := reflectIso _ (series_solid hp)
  let t := reflectIso _ (completion_solid (w := fixedBase p) (fun _ => hp))
  apply bij_square _ _ ((Iso.refl _).homCongr e.symm)
    (Equiv.piCongrRight fun _ => (Iso.refl _).homCongr t.symm) _ (read_shift hp n)
  intro u
  funext i
  change (Iso.refl _).homCongr t.symm (u ≫ read hp i) =
    ((Iso.refl _).homCongr e.symm u) ≫ _
  have h : e.inv ≫ fromHeart.map (coord (Adic p) i) = read hp i ≫ t.inv :=
    (solidCounit.inv.naturality (read hp i)).symm
  rw [Iso.homCongr_apply,Iso.homCongr_apply,Iso.refl_inv,Category.id_comp,
    Category.id_comp,Iso.symm_hom,Iso.symm_hom,Category.assoc,Category.assoc,h]

def identify (hp : 2 ≤ p) : D₀ (series p) ⟶ star (integral p) p :=
  ((evaluate_bijective hp (D₀ (series p))).2 (fun i => fromHeart.map (coord (Adic p) i))).choose

lemma identify_eval (hp : 2 ≤ p) (i : ℕ) :
    identify hp ≫ evaluate p i = fromHeart.map (coord (Adic p) i) :=
  congrFun (((evaluate_bijective hp (D₀ (series p))).2
    (fun j => fromHeart.map (coord (Adic p) j))).choose_spec) i

lemma identify_iso (hp : 2 ≤ p) : IsIso (identify hp) := by
  apply iso_test
  intro n
  rw [← Function.Bijective.of_comp_iff' (evaluate_bijective hp (U⟦-n⟧))]
  convert test_read hp n using 1
  funext u i
  change (u ≫ identify hp) ≫ evaluate p i = _
  rw [Category.assoc,identify_eval]

def rev (hp : 2 ≤ p) : D₀ (integral p) ≅ star (series p) p :=
  (dualSeries hp).symm ≪≫ (ihom _).mapIso
    (reflectIso _ (completion_solid (w := fixedBase p) (fun _ => hp))).symm

def forward (hp : 2 ≤ p) := @asIso _ _ _ _ (identify hp) (identify_iso hp)

def transpose (hp : 2 ≤ p) : integral p ⟶ series p :=
  (arrows (series_solid hp)).symm ((rev hp).hom ≫
    premap (fromHeart.map (embedding p)) _ ≫ (forward hp).inv)

lemma transpose_spec (hp : 2 ≤ p) :
    fromHeart.map (transpose hp) ≫ identify hp = (rev hp).hom ≫ premap (fromHeart.map (embedding p)) _ := by
  have h := (arrows (series_solid hp)).apply_symm_apply ((rev hp).hom ≫
    premap (fromHeart.map (embedding p)) _ ≫ (forward hp).inv)
  rw [arrows_apply] at h
  change fromHeart.map (transpose hp) = _ at h
  change _ ≫ (forward hp).hom = _
  rw [h,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]

def relabel (hp : 2 ≤ p) : Points (integral p) ≃ (series p ⟶ Adic p) :=
  ((atom (integral_solid hp)).trans ((Iso.refl _).homCongr (rev hp))).trans
    (value hp _).symm

lemma restriction_point (hp : 2 ≤ p) (x : Points (integral p)) :
    atom (series_solid hp) (x ≫ transpose hp) ≫ identify hp =
      value hp _ (embedding p ≫ relabel hp x) := by
  have he : value hp _ (relabel hp x) = atom (integral_solid hp) x ≫ (rev hp).hom := by
    unfold relabel
    rw [Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.trans_apply,
      Iso.homCongr_apply,Iso.refl_inv,Category.id_comp]
  rw [value_comp,he,atom_apply,atom_apply,fromHeart.map_comp,Category.assoc,
    Category.assoc,transpose_spec,Category.assoc,Category.assoc]

end CondensedApex.Corona
