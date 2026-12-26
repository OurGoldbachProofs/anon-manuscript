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

local notation "NQ" => cZero (corona p)

/-- Restriction on generators using the two normalized sources. -/
def slot (hp : 2 ≤ p) (i : ℕ) : NQ ⟶ corona p :=
  (arrows (corona_solid hp)).symm ((series_model hp).inv ≫
    premap (fromHeart.map (embedding p)) _ ≫ (integral_model hp).hom ≫ sumProjection _ i)

def restrictToGenerators (hp : 2 ≤ p) : NQ ⟶ productSpace (corona p) := assemble (slot hp)

abbrev ringObject (hp : 2 ≤ p) := kernel (restrictToGenerators hp)

theorem solid_ring (hp : 2 ≤ p) : IsLightSolid (ringObject hp) := by
  apply isLightSolid_limit (parallelPair (restrictToGenerators hp) 0)
  intro j
  cases j
  · exact null_solid hp
  exact isLightSolid_pi_nat _ fun _ => corona_solid hp

lemma restrict_zero (hp : 2 ≤ p) (g : X ⟶ NQ) :
    g ≫ restrictToGenerators hp = 0 ↔
    fromHeart.map g ≫ (series_model hp).inv ≫ premap (fromHeart.map (embedding p))
      (D₀ (corona p)) = 0 := by
  have a (i : ℕ) : fromHeart.map (slot hp i) = (series_model hp).inv ≫
      premap (fromHeart.map (embedding p)) _ ≫ (integral_model hp).hom ≫
      sumProjection (D₀ (corona p)) i := by
    rw [← arrows_apply (corona_solid hp),slot,Equiv.apply_symm_apply]
  let u := fromHeart.map g ≫ (series_model hp).inv ≫ premap
    (fromHeart.map (embedding p)) (D₀ (corona p))
  have e (i : ℕ) : g ≫ restrictToGenerators hp ≫ coord _ i = 0 ↔
      (u ≫ (integral_model hp).hom) ≫ sumProjection _ i = 0 := by
    rw [restrictToGenerators,assemble_coord,← (arrows (corona_solid hp)).injective.eq_iff,
      arrows_apply,arrows_apply,fromHeart.map_zero,fromHeart.map_comp,a]
    simp only [u,Category.assoc]
  constructor
  · intro h
    apply (cancel_mono (integral_model hp).hom).mp
    apply (sum_represented _ _).1
    funext i
    exact ((e i).mp (by rw [← Category.assoc,h,zero_comp])).trans
      (by simp)
  intro h
  apply Pi.hom_ext
  intro i
  rw [Category.assoc,zero_comp]
  exact (e i).mpr (by unfold u; rw [h,zero_comp,zero_comp])

end CondensedZenith.Endomorphism
