import CondensedDeepExt.HomTable

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
open scoped TensorProduct
namespace CondensedDeepExt

variable {p : ℕ} {M : LightCondAb}

lemma radix_injective (hp : 2 ≤ p) : Function.Injective (act (radix (fixedBase p)) ℤ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨f,rfl⟩ := coeff_surjective x
  rw [act_coeff] at hx
  have h : radix (fixedBase p) ≫ f = 0 := coeff_injective (hx.trans (map_zero (coeff _)).symm)
  let g := cokernel.desc _ _ h
  have hg : g = 0 := (hom_completion_zero (w := fixedBase p) (fun _ => hp)).elim _ _
  unfold g at hg
  have hf : f = 0 := by rw [← cokernel.π_desc _ _ h, hg, comp_zero]
  rw [hf, map_zero]

def toPrimary (hp : 2 ≤ p) : Terms ℤ →+ Primary p :=
  (ext_adic hp).toAddMonoidHom.comp (classes (radix_mono (w := fixedBase p) (fun _ => hp)) ℤ)

lemma toPrimary_onto (hp : 2 ≤ p) : Function.Surjective (toPrimary hp) :=
  (ext_adic hp).surjective.comp (classes_onto _)

lemma toPrimary_exact (hp : 2 ≤ p) :
    Function.Exact (act (radix (fixedBase p)) ℤ) (toPrimary hp) := by
  intro x
  change ext_adic hp (classes _ ℤ x) = 0 ↔ _
  rw [map_eq_zero_iff _ (ext_adic hp).injective, classes_exact]
  rfl

abbrev primarySequence (hp : 2 ≤ p) := ShortComplex.mk (discreteArrow (act (radix (fixedBase p)) ℤ))
  (discreteArrow (toPrimary hp)) (disc_zero (toPrimary_exact hp))

theorem primary_sequence (hp : 2 ≤ p) : (primarySequence hp).ShortExact :=
  disc_sequence (radix_injective hp) (toPrimary_exact hp) (toPrimary_onto hp)

attribute [local instance] discrete_additive

lemma shifted_head (a : ℤ) : act right ℤ (Finsupp.single 0 a) = 0 :=
  (act_right_ker _).mpr ⟨_,rfl⟩

lemma shifted_step (n : ℕ) (a : ℤ) :
    act right ℤ (Finsupp.single (n+1) a) = Finsupp.single n a := by
  apply Finsupp.ext
  intro i
  simp only [act_right, Finsupp.single_apply, Nat.succ.injEq]

lemma primary_head (hp : 2 ≤ p) : summand 0 ≫ (primarySequence hp).f = 0 - p • summand 0 := by
  change discreteFunctor.map (basisArrow 0) ≫ discreteFunctor.map _ =
    0 - p • discreteFunctor.map (basisArrow 0)
  rw [← discreteFunctor.map_comp, ← discreteFunctor.map_nsmul,
    ← discreteFunctor.map_zero, ← discreteFunctor.map_sub]
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change act (radix (fixedBase p)) ℤ (Finsupp.single 0 a) =
    0 - p • Finsupp.single 0 a
  rw [radix, act_comp, act_tower_single, map_sub, shifted_head, shifted_step,
    Finsupp.smul_single]

lemma primary_step (hp : 2 ≤ p) (n : ℕ) : summand (n+1) ≫ (primarySequence hp).f =
    summand n - p • summand (n+1) := by
  change discreteFunctor.map (basisArrow (n+1)) ≫ discreteFunctor.map _ =
    discreteFunctor.map _ - _ • discreteFunctor.map _
  rw [← discreteFunctor.map_comp, ← discreteFunctor.map_nsmul, ← discreteFunctor.map_sub]
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change act (radix (fixedBase p)) ℤ (Finsupp.single (n+1) a) =
    Finsupp.single n a - p • Finsupp.single (n+1) a
  rw [radix, act_comp, act_tower_single, map_sub, shifted_step, shifted_step,
    Finsupp.smul_single]

lemma primary_delta_zero (hp : 2 ≤ p) (f : integerSum ⟶ M) :
    telescopeCoordinates M ((primarySequence hp).f ≫ f) 0 =
       0 - p • telescopeCoordinates M f 0 := by
  rw [telescope_apply, ← Category.assoc, primary_head, Preadditive.sub_comp, zero_comp,
    Preadditive.nsmul_comp, map_sub, map_zero, map_nsmul, telescope_apply]

lemma primary_delta_step (hp : 2 ≤ p) (f : integerSum ⟶ M) (i : ℕ) :
    telescopeCoordinates M ((primarySequence hp).f ≫ f) (i+1) = telescopeCoordinates M f i -
      p • telescopeCoordinates M f (i+1) := by
  rw [telescope_apply, ← Category.assoc, primary_step, Preadditive.sub_comp,
    Preadditive.nsmul_comp, map_sub, map_nsmul, telescope_apply, telescope_apply]

end CondensedDeepExt
