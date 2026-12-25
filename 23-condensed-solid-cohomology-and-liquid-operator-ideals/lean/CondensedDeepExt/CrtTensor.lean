import CondensedDeepExt.TensorInversion

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory CategoryTheory.Pretriangulated
open DerivedCondensed.Light SolidDerivedAPI
open LiquidNullSequence CondensedDeep
namespace CondensedDeepExt.Solid
local notation "A" => LightCondAb
local notation "D" => DerivedCategory A
local notation "Z" => (𝟙_ LightCondAb)
variable [HasDerivedCategory LightCondAb]

section Local

omit [HasDerivedCategory LightCondAb]

attribute [local instance] discrete_additive
variable {p : ℕ}

lemma local_fraction_exact (hp : 2 ≤ p) :
    Function.Exact (act (tower (fixedBase p)) ℤ) (fraction (fixedBase p)).rangeRestrict := by
  intro x
  rw [Subtype.ext_iff]
  change fraction (fixedBase p) x = 0 ↔ _
  rw [← circle_kernel (w := fixedBase p) (fun _ => hp), classes_exact]
  rfl

abbrev locSequence (hp : 2 ≤ p) := ShortComplex.mk
  (discreteArrow (act (tower (fixedBase p)) ℤ))
  (discreteArrow (fraction (fixedBase p)).rangeRestrict)
  (disc_zero (local_fraction_exact hp))

lemma loc_sequence (hp : 2 ≤ p) : (locSequence hp).ShortExact :=
  disc_sequence (act_injective _) (local_fraction_exact hp) (AddMonoidHom.rangeRestrict_surjective _)

lemma loc_step (hp : 2 ≤ p) (n : ℕ) : summand n ≫ (locSequence hp).f =
    summand n - p • summand (n+1) := by
  change discreteFunctor.map (basisArrow n) ≫ discreteFunctor.map _ =
    discreteFunctor.map _ - _ • discreteFunctor.map _
  rw [← discreteFunctor.map_comp, ← discreteFunctor.map_nsmul, ← discreteFunctor.map_sub]
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change act (tower (fixedBase p)) ℤ (Finsupp.single n a) =
    Finsupp.single n a - p • Finsupp.single (n+1) a
  rw [act_tower_single, Finsupp.smul_single]

lemma loc_begin (hp : 2 ≤ p) :
    summand 0 ≫ (locSequence hp).g = discreteArrow (locInteger p) := by
  change discreteFunctor.map _ ≫ discreteFunctor.map _ = discreteFunctor.map _
  rw [← discreteFunctor.map_comp]
  rfl

end Local

theorem loc_tensor_invert {p : ℕ} (hp : 2 ≤ p) (X : DSolid) (h : IsIso (p • 𝟙 X)) :
    IsIso (X ◁ fromHeart.map (localUnit p)) := by
  have hr := telescope_tensor (w := fun _ => p) (loc_sequence hp) (loc_step hp) X (fun _ => h)
  rw [loc_begin hp] at hr
  rw [localUnit, fromHeart.map_comp, whiskerLeft_comp]
  infer_instance

end CondensedDeepExt.Solid
