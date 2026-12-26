import CondensedFrontier.DiscreteNull
import CondensedFrontier.Difference

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open LiquidNullSequence DerivedCondensed.Light CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt
namespace CondensedFrontier
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
local notation "Fr" => LiquidNullSequence.Free

attribute [local instance] copies_limits copies_colimits power_add
variable {X : A} {p : ℕ}

def finiteUnit : integerSum ≅ cZero Z :=
  let e := @asIso _ _ _ _ (finiteMap ℤ) (finite_iso ℤ)
  (show integerSum ≅ cZero (disc ℤ) from e) ≪≫ Null.mapIso unitDiscrete.symm

lemma functor_scalar (F : A ⥤ A) [F.Additive] (k : ℕ) (h : IsIso (k • 𝟙 X)) :
    IsIso (k • 𝟙 (F.obj X)) := by
  have e := Functor.map_isIso F (k • 𝟙 X)
  rw [F.map_nsmul,F.map_id] at e
  exact e

def scalarRestriction (hp : 2 ≤ p) (F : A ⥤ A) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (n : ℕ) :
    Ext.{0} (F.obj (Adic p)) (Adic p) n ≃+ Ext.{0} (F.obj Z) (Adic p) n :=
  restrictExt ((diagonal_sequence (w := fixedBase p) (fun _ => hp)).map_of_exact F)
    (complete_orthogonal hp (functor_scalar F p (local_circle_mul_iso p))) n

def scalarHom (hp : 2 ≤ p) (F : A ⥤ A) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    (F.obj (Adic p) ⟶ Adic p) ≃+ (F.obj Z ⟶ Adic p) :=
  (Ext.addEquiv₀.symm.trans (scalarRestriction hp F 0)).trans Ext.addEquiv₀

lemma scalarHom_apply (hp : 2 ≤ p) (F : A ⥤ A) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (f : F.obj (Adic p) ⟶ Adic p) :
    scalarHom hp F f = F.map (diagonal (fixedBase p)) ≫ f := by
  apply (Ext.mk₀_bijective _ _).injective
  change Ext.addEquiv₀.symm (Ext.addEquiv₀
    ((Ext.mk₀ (F.map (diagonal (fixedBase p)))).comp (Ext.mk₀ f) (zero_add 0))) = _
  rw [AddEquiv.symm_apply_apply,Ext.mk₀_comp_mk₀]

def generators (p : ℕ) : integerSum ⟶ integral p :=
  finiteUnit.hom ≫ Null.map (diagonal (fixedBase p))

def onGenerators (hp : 2 ≤ p) : (integral p ⟶ Adic p) ≃+ (integerSum ⟶ Adic p) :=
  (scalarHom hp Null).trans
    { toFun := fun f => finiteUnit.hom ≫ f
      invFun := fun f => finiteUnit.inv ≫ f
      left_inv := fun f => finiteUnit.inv_hom_id_assoc f
      right_inv := fun f => finiteUnit.hom_inv_id_assoc f
      map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _ }

lemma onGenerators_apply (hp : 2 ≤ p) (f : integral p ⟶ Adic p) :
    onGenerators hp f = generators p ≫ f := by
  change finiteUnit.hom ≫ scalarHom hp Null f = _
  rw [scalarHom_apply,generators,Category.assoc]

def integralDual (hp : 2 ≤ p) : (integral p ⟶ Adic p) ≃+ (ℕ → Points (Adic p)) :=
  (onGenerators hp).trans (telescopeCoordinates _)

theorem integral_ext (hp : 2 ≤ p) (n : ℕ) :
    Subsingleton (Ext.{0} (integral p) (Adic p) (n+1)) := by
  have := integer_sum_projective
  have := Ext.subsingleton_of_projective.{0} integerSum (Adic p) n
  exact ((scalarRestriction hp Null (n+1)).trans
    (extSourceIso _ finiteUnit.symm _)).toEquiv.subsingleton

def seriesDual (hp : 2 ≤ p) : (series p ⟶ Adic p) ≃+ Points (integral p) :=
  (scalarHom hp powerFunctor).trans
    (nullProbe (completion_solid (w := fixedBase p) (fun _ => hp)))

theorem series_ext (hp : 2 ≤ p) (n : ℕ) :
    Subsingleton (Ext.{0} (series p) (Adic p) (n+1)) := by
  have : Subsingleton (Ext.{0} (powerFunctor.obj Z) (Adic p) (n+1)) :=
    prod_ext (completion_solid (w := fixedBase p) (fun _ => hp)) n
  exact (scalarRestriction hp powerFunctor (n+1)).toEquiv.subsingleton

theorem integral_derived (hp : 2 ≤ p) :
    SingleHom (integral p) (Adic p) 0 (ℕ → Points (Adic p)) :=
  (pure_zero (integralDual hp) (integral_ext hp)).single

theorem series_derived (hp : 2 ≤ p) :
    SingleHom (series p) (Adic p) 0 (Points (integral p)) :=
  (pure_zero (seriesDual hp) (series_ext hp)).single

end CondensedFrontier
