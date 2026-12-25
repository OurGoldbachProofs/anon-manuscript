import CondensedDeep.Discrete
import CondensedDeep.Approximation

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory
open DerivedCondensed.Examples
namespace CondensedDeep
open Approximation CondensedAnalytic.LiquidTheory.Generator Preadditive

variable {T : LightProfinite.{0}}
local notation "S" => LiquidNullSequence.Seq

/-- The difference of successive approximations factors through the reduced sequence,
even before reflection. This is a factorization of sheaf maps, not a test on points. -/
theorem increment_factor (t : T) :
    ∃ (u : P ⊗ Fr T ⟶ P) (v : P ⟶ Fr T),
      (difference ▷ Fr T) ≫ sectionFactor T (path t) = u ≫ v := by
  obtain ⟨a,ha⟩ := increment_descend t
  let c : Point ⟶ S ⊗ T := CompHausLike.ofHom _ ⟨fun _ => (OnePoint.infty,t),continuous_const⟩
  have hz : base ≫ a = 0 := by
    have e := congrArg (FrMap c ≫ ·) ha
    have h₁ : c ≫ encode t = point OnePoint.infty := rfl
    have h₂ : c ≫ later t = c ≫ approxMap t := rfl
    unfold increment FrMap at e
    rw [← Category.assoc, ← Functor.map_comp, h₁, comp_sub, ← Functor.map_comp,
      ← Functor.map_comp, h₂, sub_self] at e
    exact e
  let b : NullSection T P := ⟨FrMap (encode t) ≫ cokernel.π base, by
    let p : Point ⊗ T ⟶ Point := CompHausLike.ofHom _ ⟨fun _ => PUnit.unit,continuous_const⟩
    have h : (point OnePoint.infty ▷ T) ≫ encode t = p ≫ point OnePoint.infty := rfl
    unfold FrMap
    rw [← Category.assoc, ← Functor.map_comp,h,Functor.map_comp, Category.assoc,
      show freeProfinite.map (point OnePoint.infty) = base from rfl, cokernel.condition,
      comp_zero]⟩
  refine ⟨sectionFactor T b, cokernel.desc _ _ hz, ?_⟩
  apply (cancel_epi (sectionProjection T)).mp
  rw [← Category.assoc, projection_difference, sub_comp, Category.assoc, projection_factor,
    ← Category.assoc, projection_factor]
  change (deltaSection T (path t)).val = (FrMap (encode t) ≫ cokernel.π base) ≫ _
  rw [path_diff, Category.assoc, cokernel.π_desc, ha]

theorem compact_factor (T : LightProfinite.{0}) :
    ∃ (i : Fr T ⟶ P ⊗ Fr T) (a : P ⊗ Fr T ⟶ Fr T) (u : P ⊗ Fr T ⟶ P)
      (v : P ⟶ Fr T) (j : Fr T ⟶ Fr Point) (b : Fr Point ⟶ Fr T),
      (difference ▷ Fr T) ≫ a = u ≫ v ∧ i ≫ a + j ≫ b = 𝟙 (Fr T) := by
  cases isEmpty_or_nonempty T with
  | inl he =>
    have ht : IsInitial T := IsInitial.ofUniqueHom (fun _ =>
      CompHausLike.ofHom _ ⟨isEmptyElim,continuous_iff_continuousAt.mpr fun x => isEmptyElim x⟩)
      (fun _ _ => ConcreteCategory.hom_ext _ _ (fun x => isEmptyElim x))
    exact ⟨0,0,0,0,0,0,by rw [comp_zero,comp_zero],(ht.isInitialObj freeProfinite T).hom_ext _ _⟩
  | inr hn =>
    let t := Classical.choice hn
    obtain ⟨u,v,h⟩ := increment_factor t
    let c : Point ⟶ T := CompHausLike.ofHom _ ⟨fun _ => t,continuous_const⟩
    let q : T ⟶ Point := CompHausLike.ofHom _ ⟨fun _ => PUnit.unit,continuous_const⟩
    let i := Dirac.slice T (OnePoint.some 0)
    refine ⟨FrMap i ≫ sectionProjection T,sectionFactor T (path t),u,v,FrMap q,FrMap c,h,?_⟩
    rw [Category.assoc,projection_factor]
    change FrMap i ≫ (FrMap (second T) - FrMap (approxMap t)) + _ = _
    unfold FrMap
    rw [comp_sub, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      show i ≫ second T = 𝟙 T from rfl, show i ≫ approxMap t = q ≫ c from rfl,
      sub_add_cancel, CategoryTheory.Functor.map_id]

abbrev measure (T : LightProfinite.{0}) : LightCondAb := (solidify.obj (Fr T)).obj
abbrev diracMap (T : LightProfinite.{0}) : Fr T ⟶ measure T := reflection.unit.app (Fr T)
theorem measure_solid (T : LightProfinite.{0}) : IsLightSolid (measure T) :=
  (solidify.obj (Fr T)).property

theorem dirac_universal (T : LightProfinite.{0}) {M : LightCondAb} (h : IsLightSolid M) :
    Function.Bijective (fun f : measure T ⟶ M => diracMap T ≫ f) :=
  unit_local (Fr T) M h

/-- An actual splitting of the identity after reflection. -/
theorem measure_factor (T : LightProfinite.{0}) :
    ∃ (i : measure T ⟶ ProdZ) (a : ProdZ ⟶ measure T)
      (j : measure T ⟶ Fr Point) (b : Fr Point ⟶ measure T),
      i ≫ a + j ≫ b = 𝟙 (measure T) := by
  obtain ⟨i,a,u,v,j,b,h,e⟩ := compact_factor T
  have hm := measure_solid T
  have hz : IsLightSolid ProdZ := prodZ_isLightSolid
  have hp : IsLightSolid (Fr Point) :=
    isLightSolid_of_iso int_isLightSolid (Functor.Monoidal.εIso freeProfinite)
  obtain ⟨a',ha'⟩ := (unitSequence_universal hm).surjective (v ≫ diracMap T)
  obtain ⟨k,hk⟩ := (pre_bijective_of_iso difference T hz).surjective (u ≫ unitSequence)
  have he : a ≫ diracMap T = k ≫ a' := by
    apply (pre_bijective_of_iso difference T hm).injective
    change (difference ▷ Fr T) ≫ a ≫ _ = (difference ▷ Fr T) ≫ k ≫ a'
    change unitSequence ≫ a' = v ≫ diracMap T at ha'
    change (difference ▷ Fr T) ≫ k = u ≫ unitSequence at hk
    rw [← Category.assoc,h,Category.assoc, ← Category.assoc _ k,hk,Category.assoc,← ha']
    rfl
  obtain ⟨i',hi'⟩ := (dirac_universal T hz).surjective (i ≫ k)
  obtain ⟨j',hj'⟩ := (dirac_universal T hp).surjective j
  refine ⟨i',a',j',b ≫ diracMap T,?_⟩
  apply (dirac_universal T hm).injective
  change diracMap T ≫ (_ + _) = diracMap T ≫ 𝟙 _
  change diracMap T ≫ i' = i ≫ k at hi'
  change diracMap T ≫ j' = j at hj'
  rw [comp_add, ← Category.assoc,hi',Category.assoc,← he, ← Category.assoc _ j',hj',
    ← Category.assoc, ← Category.assoc j,← add_comp,e, Category.comp_id,Category.id_comp]

end CondensedDeep
