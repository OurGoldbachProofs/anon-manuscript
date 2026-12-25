import CondensedAnalytic.LiquidTheory.DerivedEta
import CondensedAnalytic.LiquidTheory.Powers
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-! Higher Ext in light condensed abelian groups. The source can be
any countable power, and the target can be any light solid module. -/
noncomputable section
open CategoryTheory Limits LiquidNullSequence MonoidalCategory Abelian
open DerivedCondensed DerivedCondensed.Light DerivedCondensed.Examples
namespace CondensedAnalytic.LiquidTheory

theorem point_projective : Projective (Fr Point) where
  factors {E X} f e he := by
    obtain ⟨T,p,g,hp,hg⟩ := LightCondMod.factorsThru_lightProfinite_epi_of_epi ℤ e
      (S := Point) f
    obtain ⟨t, ht⟩ := (LightProfinite.epi_iff_surjective p).mp hp PUnit.unit
    let k : Point ⟶ T := CompHausLike.ofHom _ ⟨fun _ => t, continuous_const⟩
    have h : k ≫ p = 𝟙 Point := ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _
    refine ⟨FrMap k ≫ g, ?_⟩
    rw [Category.assoc, ← hg, ← Category.assoc]
    unfold FrMap freeProfinite
    rw [← Functor.map_comp, h, CategoryTheory.Functor.map_id, Category.id_comp]

theorem unit_projective : Projective (𝟙_ LightCondAb) :=
  Projective.of_iso (Functor.Monoidal.εIso freeProfinite).symm point_projective

theorem projective_of_internal (A : LightCondAb) [InternallyProjective A] : Projective A :=
  Projective.of_iso (ρ_ A) ((ihom.adjunction A).map_projective _ unit_projective)

theorem eta_ext {M : LightCondAb} (h : IsLightSolid M) (n : ℕ) :
    Function.Bijective (fun e : Ext.{0} ProdZ M n =>
      (Ext.mk₀ eta).comp e (zero_add n)) := by
  let := HasDerivedCategory.standard LightCondAb
  refine (isDerivedMorphismLocal_single_iff_ext (fun _ : Unit => eta) M).mp ?_ () n
  intro _ k
  have hm := (isDerivedLightSolid_single_iff M 0).mpr h
  exact Dirac.derived_universal _ ((derivedLightSolidProperty ℤ).le_shift k _ hm)

theorem prod_ext {M : LightCondAb} (h : IsLightSolid M) (n : ℕ) :
    Subsingleton (Ext.{0} ProdZ M (n+1)) := by
  have : Projective P := projective_of_internal (nullSeqQuotientMod ℤ)
  have : Subsingleton (Ext.{0} P M (n+1)) := Ext.subsingleton_of_projective P M n
  exact ⟨fun a b => (eta_ext h _).injective (Subsingleton.elim _ _)⟩

def powerRetract (I : Type) [Countable I] : Retract (zPower I) ProdZ := by
  let p := (Countable.exists_injective_nat I).choose
  have hp : Function.Injective p := (Countable.exists_injective_nat I).choose_spec
  let f := fun _ : I => 𝟙_ LightCondAb
  let g := fun _ : ℕ => 𝟙_ LightCondAb
  let v : ℕ → (zPower I ⟶ 𝟙_ LightCondAb) :=
    Function.extend p (Pi.π f) (fun _ => 0)
  refine ⟨Pi.lift (f := g) v, Pi.lift (f := f) (fun j => Pi.π g (p j)), ?_⟩
  apply Pi.hom_ext
  intro j
  rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, Category.id_comp]
  exact hp.extend_apply _ _ _

theorem ext_retract {C : Type*} [Category* C] [Abelian C] [HasExt.{0} C]
    {A B M : C} (r : Retract A B) {n : ℕ} (h : Subsingleton (Ext.{0} B M n)) :
    Subsingleton (Ext.{0} A M n) := by
  have he (x : Ext.{0} A M n) :
      (Ext.mk₀ r.i).comp ((Ext.mk₀ r.r).comp x (zero_add n)) (zero_add n) = x := by
    rw [← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n),
      Ext.mk₀_comp_mk₀, r.retract, Ext.mk₀_id_comp]
  refine ⟨fun x y => (he x).symm.trans ?_⟩
  rw [h.elim ((Ext.mk₀ r.r).comp x (zero_add n)) ((Ext.mk₀ r.r).comp y (zero_add n)), he]

theorem countable_ext (I : Type) [Countable I] {M : LightCondAb}
    (h : IsLightSolid M) (n : ℕ) : Subsingleton (Ext.{0} (zPower I) M (n+1)) :=
  ext_retract (powerRetract I) (prod_ext h n)

theorem countable_ext_int (I : Type) [Countable I] (n : ℕ) :
    Subsingleton (Ext.{0} (zPower I) (𝟙_ LightCondAb) (n+1)) :=
  countable_ext I int_isLightSolid n

end CondensedAnalytic.LiquidTheory
