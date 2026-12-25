import CondensedDeepExt.HomDiscrete

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
open scoped TensorProduct
namespace CondensedDeepExt

attribute [local instance] discrete_additive

lemma act_injective (w : ℕ → ℕ) : Function.Injective (act (tower w) ℤ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨f,rfl⟩ := coeff_surjective x
  rw [act_coeff] at hx
  apply Finsupp.ext
  intro i
  change coeff ℤ f i = 0
  induction i with
  | zero => rw [← transpose_zero w, hx]; rfl
  | succ i ih =>
    have he := transpose_succ w f i
    rw [hx, ih, smul_zero, sub_zero] at he
    exact he.symm

lemma fraction_exact : Function.Exact (act (tower factorialBase) ℤ) (fraction factorialBase) := by
  intro x
  rw [← circle_kernel factorial_lower, classes_exact]
  rfl

abbrev rationalSequence := ShortComplex.mk (discreteArrow (act (tower factorialBase) ℤ))
  (discreteArrow (fraction factorialBase)) (disc_zero fraction_exact)

theorem rational_sequence : rationalSequence.ShortExact :=
  disc_sequence (act_injective _) fraction_exact fraction_onto

lemma summand_relation (n : ℕ) : summand n ≫ rationalSequence.f =
    summand n - factorialBase n • summand (n+1) := by
  change discreteFunctor.map (basisArrow n) ≫ discreteFunctor.map _ =
    discreteFunctor.map _ - _ • discreteFunctor.map _
  rw [← discreteFunctor.map_comp, ← discreteFunctor.map_nsmul, ← discreteFunctor.map_sub]
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change act (tower factorialBase) ℤ (Finsupp.single n a) =
    Finsupp.single n a - factorialBase n • Finsupp.single (n+1) a
  rw [act_tower_single, Finsupp.smul_single]

variable {M : LightCondAb}

def telescopeCoordinates (M : LightCondAb) :
    (integerSum ⟶ M) ≃+ (ℕ → (Fr Point ⟶ M)) :=
  (sumHom M).trans (AddEquiv.piCongrRight fun _ => pointSections M)

lemma telescope_apply (f : integerSum ⟶ M) (i : ℕ) :
    telescopeCoordinates M f i = pointSections M (summand i ≫ f) := by
  change pointSections M (sumHom M f i) = _
  rw [sumHom_apply]

lemma telescope_delta (f : integerSum ⟶ M) (i : ℕ) :
    telescopeCoordinates M (rationalSequence.f ≫ f) i = telescopeCoordinates M f i -
      factorialBase i • telescopeCoordinates M f (i+1) := by
  rw [telescope_apply, ← Category.assoc, summand_relation, Preadditive.sub_comp,
    Preadditive.nsmul_comp, map_sub, map_nsmul, telescope_apply, telescope_apply]

theorem rational_high (M : LightCondAb) (n : ℕ) :
    Subsingleton (Ext.{0} (disc ℚ) M (n+2)) := by
  have := integer_sum_projective
  have h (e : Ext.{0} (disc ℚ) M (n+2)) : e = 0 := by
    obtain ⟨x,hx⟩ := Ext.contravariant_sequence_exact₃ rational_sequence M e
      ((Ext.subsingleton_of_projective integerSum M (n+1)).elim _ _) (by omega : 1+(n+1) = n+2)
    rw [← hx, (Ext.subsingleton_of_projective integerSum M n).elim x 0, Ext.comp_zero]
  exact ⟨fun x y => (h x).trans (h y).symm⟩

def telescopeClass (M : LightCondAb) :
    (ℕ → (Fr Point ⟶ M)) →+ Ext.{0} (disc ℚ) M 1 :=
  (rational_sequence.extClass.precomp M (show 1+0 = 1 from rfl)).comp
    (Ext.addEquiv₀.symm.toAddMonoidHom.comp (telescopeCoordinates M).symm.toAddMonoidHom)

lemma telescope_onto (M : LightCondAb) : Function.Surjective (telescopeClass M) := by
  have := integer_sum_projective
  intro x
  obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₃ rational_sequence M x
    ((Ext.subsingleton_of_projective integerSum M 0).elim _ _) (show 1 + 0 = 1 from rfl)
  obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective _ _).surjective u
  refine ⟨telescopeCoordinates M f,?_⟩
  change rational_sequence.extClass.comp
    (Ext.mk₀ ((telescopeCoordinates M).symm (telescopeCoordinates M f))) (add_zero 1) = x
  rw [AddEquiv.symm_apply_apply, hu]

lemma telescope_ker (x : ℕ → (Fr Point ⟶ M)) : telescopeClass M x = 0 ↔
    ∃ y : ℕ → (Fr Point ⟶ M), ∀ i, y i - factorialBase i • y (i+1) = x i := by
  obtain ⟨f,rfl⟩ := (telescopeCoordinates M).surjective x
  change rational_sequence.extClass.comp
    (Ext.mk₀ ((telescopeCoordinates M).symm (telescopeCoordinates M f))) (add_zero 1) = 0 ↔ _
  rw [AddEquiv.symm_apply_apply]
  constructor
  · intro h
    obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₁ rational_sequence M
      (Ext.mk₀ f) (add_zero 1) h
    obtain ⟨g,rfl⟩ := (Ext.mk₀_bijective _ _).surjective u
    rw [Ext.mk₀_comp_mk₀] at hu
    refine ⟨telescopeCoordinates M g,fun i => ?_⟩
    rw [← telescope_delta, (Ext.mk₀_bijective _ _).injective hu]
  · rintro ⟨y,hy⟩
    obtain ⟨g,rfl⟩ := (telescopeCoordinates M).surjective y
    have hg : rationalSequence.f ≫ g = f := by
      apply (telescopeCoordinates M).injective
      funext i
      rw [telescope_delta,hy]
    rw [← hg, ← Ext.mk₀_comp_mk₀]
    exact rational_sequence.extClass_comp_assoc (Ext.mk₀ g)

theorem rational_hom_zero
    (h : ∀ y : ℕ → (Fr Point ⟶ M), (∀ i, y i = factorialBase i • y (i+1)) → ∀ i, y i = 0) :
    Subsingleton (disc ℚ ⟶ M) := by
  have := rational_sequence.epi_g
  have hz (f : disc ℚ ⟶ M) : f = 0 := by
    apply (cancel_epi rationalSequence.g).mp
    rw [comp_zero]
    apply (telescopeCoordinates M).injective
    rw [map_zero]
    funext i
    refine h _ (fun n => sub_eq_zero.mp ?_) i
    rw [← telescope_delta, ← Category.assoc, rationalSequence.zero, zero_comp, map_zero]
    rfl
  exact ⟨fun f g => (hz f).trans (hz g).symm⟩

theorem rational_ext_zero
    (h : ∀ x : ℕ → (Fr Point ⟶ M),
      ∃ y : ℕ → (Fr Point ⟶ M), ∀ i, y i - factorialBase i • y (i+1) = x i) :
    Subsingleton (Ext.{0} (disc ℚ) M 1) := by
  have hz (a : Ext.{0} (disc ℚ) M 1) : a = 0 := by
    obtain ⟨x,rfl⟩ := telescope_onto _ a
    exact (telescope_ker x).mpr (h x)
  exact ⟨fun f g => (hz f).trans (hz g).symm⟩

end CondensedDeepExt
