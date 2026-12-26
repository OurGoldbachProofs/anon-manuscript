import CondensedFrontier.NullRange
import CondensedFrontier.Quotient

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open LiquidNullSequence DerivedCondensed.Light CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt
namespace CondensedFrontier
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
local notation "Fr" => LiquidNullSequence.Free

attribute [local instance] copies_limits copies_colimits power_add
variable {p : ℕ}

def embedding (p : ℕ) : integral p ⟶ series p := includeSeq (Adic p)

lemma embedding_mono (hp : 2 ≤ p) : Mono (embedding p) := integral_mono hp

abbrev corona (p : ℕ) := cokernel (includeSeq (Adic p))

theorem corona_solid (hp : 2 ≤ p) : IsLightSolid (corona p) :=
  (isLightSolid_shortExact_two_of_three _ (short_quotient (integral_mono hp))).2.1
    (integral_solid hp) (series_solid hp)

theorem corona_hom (hp : 2 ≤ p) : Subsingleton (corona p ⟶ Adic p) := by
  apply quotient_hom (embedding p)
  intro f hf
  apply (scalarHom hp powerFunctor).injective
  rw [map_zero]
  apply rows_ext (w := fixedBase p) (fun _ => hp)
  intro i j
  have he : weights hp (embedding p ≫ f) j = dirac j ≫ scalarHom hp powerFunctor f :=
    restrict_weight hp f j
  rw [hf,map_zero] at he
  unfold rows
  rw [coeff_dirac,coeff_dirac,← Category.assoc,← he,← Category.assoc,comp_zero]
  rfl

def pointQuot (p : ℕ) : (ℕ → Points (Adic p)) →+ Points (corona p) :=
  AddMonoidHom.mk' (fun v => (projections (Fr Point) (Adic p)).symm v ≫
    cokernel.π (includeSeq (Adic p))) (by
      intro v w
      rw [map_add,Preadditive.add_comp])

lemma pointQuot_onto (p : ℕ) : Function.Surjective (pointQuot p) := by
  intro a
  have := point_projective
  let f := Projective.factorThru a (cokernel.π (includeSeq (Adic p)))
  refine ⟨projections (Fr Point) (Adic p) f,?_⟩
  change (projections _ _).symm _ ≫ _ = a
  rw [AddEquiv.symm_apply_apply,Projective.factorThru_comp]

lemma pointQuot_zero (hp : 2 ≤ p) (v : ℕ → Points (Adic p)) :
    pointQuot p v = 0 ↔ ∃ u : Points (nullObject (Adic p)), ∀ i, u ≫ item _ i = v i := by
  have := integral_mono hp
  change assemble v ≫ cokernel.π (includeSeq (Adic p)) = 0 ↔ _
  constructor
  · intro h
    let u := Abelian.monoLift _ _ h
    refine ⟨u,fun i => ?_⟩
    have he : u ≫ includeSeq _ = assemble v := Abelian.monoLift_comp _ _ _
    rw [← assemble_coord v i,← he,Category.assoc,includeSeq,assemble_coord]
  · rintro ⟨u,hu⟩
    have he : u ≫ includeSeq _ = assemble v := by
      apply Pi.hom_ext
      intro i
      change _ ≫ coord _ i = _ ≫ coord _ i
      rw [Category.assoc,includeSeq,assemble_coord,assemble_coord,hu]
    rw [← he,Category.assoc,cokernel.condition,comp_zero]
lemma extension_kernel (hp : 2 ≤ p) (v : integral p ⟶ Adic p) :
    delta (embedding_mono hp) (Adic p) v = 0 ↔ pointQuot p (weights hp v) = 0 := by
  rw [delta_zero,pointQuot_zero hp,points_null (completion_solid (w := fixedBase p) (fun _ => hp))]
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨scalarHom hp powerFunctor f,fun i => (restrict_weight hp f i).symm⟩
  · rintro ⟨g,hg⟩
    obtain ⟨f,rfl⟩ := (scalarHom hp powerFunctor).surjective g
    refine ⟨f,(weights hp).injective (funext fun i => ?_)⟩
    exact (restrict_weight hp f i).trans (hg i)

def corona_ext (hp : 2 ≤ p) : Ext.{0} (corona p) (Adic p) 1 ≃+ Points (corona p) :=
  sameCokernel _ ((pointQuot p).comp (weights hp).toAddMonoidHom)
    (delta_onto (embedding_mono hp) (series_ext hp 0))
    ((pointQuot_onto p).comp (weights hp).surjective) (extension_kernel hp)

theorem corona_high (hp : 2 ≤ p) (n : ℕ) :
    Subsingleton (Ext.{0} (corona p) (Adic p) (n+2)) :=
  quotient_high (integral_mono hp) n (integral_ext hp n) (series_ext hp (n+1))

theorem corona_derived (hp : 2 ≤ p) :
    SingleHom (corona p) (Adic p) 1 (Points (corona p)) :=
  (pure_one (corona_hom hp) (corona_ext hp) (corona_high hp)).single

end CondensedFrontier
