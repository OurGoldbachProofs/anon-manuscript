import CondensedApex.FactorialDual
import CondensedFrontier.Basis
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Adelic
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
open CondensedAnalytic.LiquidTheory CategoryTheory.Abelian
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
attribute [local instance] HasDerivedCategory.standard copies_limits copies_colimits power_add
local notation "U" => D₀ ProdZ
local notation "H" => ProfiniteIntegers
variable {X Y : A} {w : ℕ → ℕ}

open MonoidalClosed

def extendUnit (u : Z ⟶ nullObject Z) (Y : A) : Y ⟶ nullObject Y :=
  curry ((((ρ_ P).inv ≫ uncurry u) ▷ Y) ≫ (λ_ Y).hom)

theorem naturalUnit (u : Z ⟶ nullObject Z) (f : Z ⟶ X) :
    u ≫ Null.map f = f ≫ extendUnit u X := by
  apply (ihom.adjunction P).homEquiv _ _ |>.symm.injective
  change uncurry (u ≫ (ihom P).map f) = uncurry (f ≫ extendUnit u X)
  rw [uncurry_natural_right,uncurry_natural_left,extendUnit,uncurry_curry,
    ← Category.assoc,whisker_exchange,Category.assoc,leftUnitor_naturality]
  rw [← Category.assoc,unitors_equal, rightUnitor_naturality,Category.assoc,
    Category.assoc (ρ_ P).inv,Iso.hom_inv_id_assoc]

def spike (i : ℕ) : Z ⟶ nullObject Z := atUnit.inv ≫ basis i ≫ finiteUnit.hom

lemma spike_item (i : ℕ) : spike i ≫ item Z i = 𝟙 Z := by
  have he := congrArg (· ≫ coord Z i) ((basis_finite i).trans (dirac_single i).symm)
  have k : includeSeq Z ≫ coord Z i = item Z i := assemble_coord _ _
  erw [Category.assoc (basis i),Category.assoc finiteUnit.hom,k,
    Category.assoc atUnit.hom (single Z i),single_coord,ite_eq_left rfl,Category.comp_id] at he
  change (atUnit.inv ≫ basis i ≫ finiteUnit.hom) ≫ _ = _
  erw [Category.assoc atUnit.inv (basis i ≫ finiteUnit.hom),Category.assoc (basis i) finiteUnit.hom,he,Iso.inv_hom_id]

theorem split_item (i : ℕ) : extendUnit (spike i) H ≫ item H i = 𝟙 H := by
  apply ((Ext.addEquiv₀.symm.trans (profiniteRestriction factorial_lower 0)).trans Ext.addEquiv₀).injective
  apply (Ext.mk₀_bijective _ _).injective
  change Ext.addEquiv₀.symm (Ext.addEquiv₀
    ((Ext.mk₀ (diagonal factorialBase)).comp (Ext.mk₀ _) (zero_add 0))) =
    Ext.addEquiv₀.symm (Ext.addEquiv₀
    ((Ext.mk₀ (diagonal factorialBase)).comp (Ext.mk₀ _) (zero_add 0)))
  erw [AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply,Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀,← Category.assoc,← naturalUnit,Category.assoc (spike i),Category.comp_id]
  have k : Null.map (diagonal factorialBase) ≫ item H i = item Z i ≫ diagonal factorialBase :=
    item_natural i _
  erw [k,← Category.assoc (spike i),spike_item,Category.id_comp]

theorem integer_zero : Subsingleton (integers ⟶ disc ℤ) := by
  have := diagonal_mono factorial_lower
  have eq (f : integers ⟶ disc ℤ) : f = 0 := by
    apply (cancel_mono (unitDiscrete.inv ≫ diagonal factorialBase)).mp
    rw [zero_comp]
    apply readHom.injective
    rw [map_zero]
    let d := diagonal factorialBase
    have z : finiteUnit.hom ≫ Null.map d ≫ f = 0 := by
      apply (observe _).injective
      rw [map_zero]
      funext i
      rw [observe_apply]
      apply (cancel_epi atUnit.inv).mp
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
      change (spike i ≫ Null.map d) ≫ f = _ ≫ 0
      erw [naturalUnit,Category.assoc d,(hom_completion_zero factorial_lower).elim
        (extendUnit (spike i) H ≫ f) 0,comp_zero]
    change Ext.addEquiv₀ ((Ext.mk₀ finiteUnit.hom).comp
      ((Ext.mk₀ (Null.map d)).comp (Ext.mk₀ _) (zero_add 0)) (zero_add 0)) = 0
    rw [Ext.mk₀_comp_mk₀,Ext.mk₀_comp_mk₀,← Category.assoc (Null.map d) f,
      ← Category.assoc finiteUnit.hom,z,zero_comp,Ext.mk₀_zero,map_zero]
  exact ⟨fun _ _ => (eq _).trans (eq _).symm⟩

theorem torsion_summand (i : ℕ) (n : ℕ) :
    Function.Injective ((Ext.mk₀ (item H i)).precomp (disc ℤ) (zero_add n)) := by
  apply Function.LeftInverse.injective
    (g := (Ext.mk₀ (extendUnit (spike i) H)).precomp (disc ℤ) (zero_add n))
  intro x
  change (Ext.mk₀ _).comp ((Ext.mk₀ _).comp x (zero_add n)) (zero_add n) = x
  rw [← Ext.comp_assoc _ _ _ (add_zero 0) (zero_add n) (by omega : 0+0+n = n),
    Ext.mk₀_comp_mk₀,split_item,Ext.mk₀_id_comp]

end CondensedApex.Adelic
