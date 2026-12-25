import CondensedDeepExt.HomQuotient

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
open scoped TensorProduct
namespace CondensedDeepExt

abbrev discreteFunctor := LightCondMod.LocallyConstant.functor ℤ

lemma discrete_limits : PreservesFiniteLimits discreteFunctor := by
  have : PreservesFiniteLimits (LightCondensed.discrete (ModuleCat.{0} ℤ)) := by
    unfold LightCondensed.discrete constantSheaf
    infer_instance
  exact preservesFiniteLimits_of_natIso (LightCondMod.LocallyConstant.functorIsoDiscrete ℤ).symm

lemma discrete_colimits : PreservesColimitsOfSize.{0,0} discreteFunctor :=
  (LightCondMod.LocallyConstant.adjunction ℤ).leftAdjoint_preservesColimits

attribute [local instance] discrete_limits discrete_colimits

lemma discrete_additive : discreteFunctor.Additive :=
  CategoryTheory.Functor.additive_of_preserves_binary_products discreteFunctor

attribute [local instance] discrete_additive

def integerPoint : disc ℤ ≅ Fr Point := unitDiscrete.symm ≪≫ unitPoint

lemma integer_projective : Projective (disc ℤ) :=
  Projective.of_iso integerPoint.symm point_projective

def pointSections (M : LightCondAb) : (disc ℤ ⟶ M) ≃+ (Fr Point ⟶ M) where
  toFun := fun f => integerPoint.inv ≫ f
  invFun := fun f => integerPoint.hom ≫ f
  left_inv f := integerPoint.hom_inv_id_assoc f
  right_inv f := integerPoint.inv_hom_id_assoc f
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _

abbrev integerSum := disc (Terms ℤ)

def basisArrow (n : ℕ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (Terms ℤ) :=
  ModuleCat.ofHom (Finsupp.lsingle n)

def summand (n : ℕ) : disc ℤ ⟶ integerSum := discreteFunctor.map (basisArrow n)

def moduleSumHom (N : ModuleCat.{0} ℤ) :
    (ModuleCat.of ℤ (Terms ℤ) ⟶ N) ≃+ (ℕ → (ModuleCat.of ℤ ℤ ⟶ N)) :=
  let a : (ℕ → ℤ →ₗ[ℤ] N) ≃+ (Terms ℤ →ₗ[ℤ] N) :=
    (Finsupp.lsum (σ := RingHom.id ℤ) (α := ℕ) (M := ℤ) (N := N) ℕ).toAddEquiv
  (ModuleCat.homAddEquiv.trans a.symm).trans
    (AddEquiv.piCongrRight fun _ => ModuleCat.homAddEquiv.symm)

lemma moduleSumHom_apply (N : ModuleCat.{0} ℤ) (f : ModuleCat.of ℤ (Terms ℤ) ⟶ N)
    (i : ℕ) : moduleSumHom N f i = basisArrow i ≫ f := rfl

def adjointMap (X : ModuleCat.{0} ℤ) (M : LightCondAb) :
    (discreteFunctor.obj X ⟶ M) ≃+ (X ⟶ (LightCondensed.underlying (ModuleCat ℤ)).obj M) :=
  (LightCondMod.LocallyConstant.adjunction ℤ).homAddEquiv X M

def sumHom (M : LightCondAb) : (integerSum ⟶ M) ≃+ (ℕ → (disc ℤ ⟶ M)) :=
  ((adjointMap (ModuleCat.of ℤ (Terms ℤ)) M).trans (moduleSumHom _)).trans
    (AddEquiv.piCongrRight fun _ => (adjointMap (ModuleCat.of ℤ ℤ) M).symm)

lemma sumHom_apply {M : LightCondAb} (f : integerSum ⟶ M) (i : ℕ) :
    sumHom M f i = summand i ≫ f := by
  let g := adjointMap (ModuleCat.of ℤ ℤ) M
  change g.symm (moduleSumHom _ (adjointMap _ M f) i) = _
  rw [moduleSumHom_apply, AddEquiv.symm_apply_eq]
  exact ((LightCondMod.LocallyConstant.adjunction ℤ).homEquiv_naturality_left
    (basisArrow i) f).symm

lemma integer_sum_projective : Projective integerSum where
  factors {E M} f e _ := by
    have := integer_projective
    let a := fun i => Projective.factorThru (summand i ≫ f) e
    obtain ⟨g,hg⟩ := (sumHom E).surjective a
    refine ⟨g,(sumHom M).injective ?_⟩
    funext i
    rw [sumHom_apply, ← Category.assoc, ← sumHom_apply, hg, sumHom_apply]
    exact Projective.factorThru_comp _ _

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def discreteArrow (u : A →+ B) : disc A ⟶ disc B :=
  discreteFunctor.map (ModuleCat.ofHom u.toIntLinearMap)

lemma disc_mono {u : A →+ B} (hu : Function.Injective u) : Mono (discreteArrow u) := by
  have : Mono (ModuleCat.ofHom u.toIntLinearMap) := (ModuleCat.mono_iff_injective _).mpr hu
  exact inferInstanceAs (Mono (discreteFunctor.map (ModuleCat.ofHom u.toIntLinearMap)))

lemma disc_epi {u : A →+ B} (hu : Function.Surjective u) : Epi (discreteArrow u) := by
  have : Epi (ModuleCat.ofHom u.toIntLinearMap) := (ModuleCat.epi_iff_surjective _).mpr hu
  exact inferInstanceAs (Epi (discreteFunctor.map (ModuleCat.ofHom u.toIntLinearMap)))

lemma disc_zero {u : A →+ B} {v : B →+ C} (h : Function.Exact u v) :
    discreteArrow u ≫ discreteArrow v = 0 := by
  unfold discreteArrow
  rw [← discreteFunctor.map_comp, ← discreteFunctor.map_zero]
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact fun x => (h _).mpr ⟨x, rfl⟩

theorem disc_sequence {u : A →+ B} {v : B →+ C} (hu : Function.Injective u)
    (h : Function.Exact u v) (hv : Function.Surjective v) :
    (ShortComplex.mk (discreteArrow u) (discreteArrow v) (disc_zero h)).ShortExact := by
  have := disc_mono hu
  have := disc_epi hv
  refine { exact := ShortComplex.exact_of_g_is_cokernel _ ?_ }
  exact CokernelCofork.mapIsColimit _ (ModuleCat.isColimitCokernelCofork
    (ModuleCat.ofHom u.toIntLinearMap) (ModuleCat.ofHom v.toIntLinearMap) h hv) discreteFunctor

end CondensedDeepExt
