import CondensedApex.DualMap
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

lemma atom_read (hp : 2 ≤ p) (x : Points (series p)) (f : integral p ⟶ Adic p) :
    atom (series_solid hp) x ≫ identify hp = value hp _ f ↔
    ∀ i, x ≫ coord _ i = unitAt p i ≫ f := by
  have e (i : ℕ) : (atom (series_solid hp) x ≫ identify hp) ≫ evaluate p i =
      value hp _ f ≫ evaluate p i ↔ x ≫ coord _ i = unitAt p i ≫ f := by
    rw [Category.assoc,identify_eval,atom_apply,Category.assoc,← fromHeart.map_comp,
      evaluate_value]
    have ht := completion_solid (w := fixedBase p) (fun _ => hp)
    rw [← atom_apply ht,← atom_apply ht]
    exact (atom ht).injective.eq_iff
  constructor
  · intro h i
    exact (e i).mp (by rw [h])
  · intro h
    apply (evaluate_bijective hp I).1
    exact funext fun i => (e i).mpr (h i)

theorem transposed (hp : 2 ≤ p) :
    ∃ e : integral p ≅ integral p, e.hom ≫ transpose hp = embedding p := by
  apply rigidity hp
  · intro x y h
    change x ≫ transpose hp = y ≫ transpose hp at h
    apply (relabel hp).injective
    apply point_inj hp
    apply (value hp _).injective
    rw [← restriction_point,← restriction_point,h]
  intro x
  obtain ⟨f,hf⟩ := (value hp _).surjective (atom (series_solid hp) x ≫ identify hp)
  have hx := (atom_read hp x f).mp hf.symm
  have h : (∃ u, u ≫ transpose hp = x) ↔ ∃ u, embedding p ≫ u = f := by
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨relabel hp u, (value hp _).injective ((restriction_point hp u).symm.trans hf.symm)⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨y,rfl⟩ := (relabel hp).surjective u
      have := identify_iso hp
      exact ⟨y, (atom (series_solid hp)).injective ((cancel_mono (identify hp)).mp
        ((restriction_point hp y).trans hf))⟩
  rw [h,point_range hp]
  apply exists_congr
  intro y
  constructor
  · intro e
    apply Pi.hom_ext
    intro i
    change (y ≫ embedding p) ≫ coord _ i = x ≫ coord _ i
    erw [embedding,Category.assoc,includeSeq,assemble_coord,e,hx]
  · intro e i
    erw [← hx,← e,embedding,Category.assoc,includeSeq,assemble_coord]

def opposite (hp : 2 ≤ p) : D₀ (integral p) ≅ star (series p) p :=
  fromHeart.mapIso (transposed hp).choose ≪≫ rev hp

theorem compatible (hp : 2 ≤ p) :
    (opposite hp).hom ≫ premap (fromHeart.map (embedding p)) (D₀ (Adic p)) =
      fromHeart.map (embedding p) ≫ (forward hp).hom := by
  rw [opposite,Iso.trans_hom,Category.assoc,← transpose_spec,
    ← Category.assoc,CategoryTheory.Functor.mapIso_hom,← fromHeart.map_comp,
    (transposed hp).choose_spec]
  rfl

end CondensedApex.Corona
