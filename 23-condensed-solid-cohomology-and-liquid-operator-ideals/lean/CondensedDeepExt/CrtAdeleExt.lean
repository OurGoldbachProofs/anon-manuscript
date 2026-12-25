import CondensedDeepExt.CrtAdele
import CondensedDeepExt.HomInteger
import Mathlib.Algebra.Category.Grp.Injective

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
namespace CondensedDeepExt

universe u

/-- A splitting in ordinary abelian groups. In particular it is not
asserted to be a splitting of the corresponding sheaf sequence. -/
def splitRational {A : Type u} {B : Type u} {C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (e : A ≃+ ℚ) (hf : Function.Injective f)
    (hex : Function.Exact f g) (hg : Function.Surjective g) : B ≃+ ℚ × C := by
  let r : A ≃+ ULift.{u} ℚ := e.trans AddEquiv.ulift.symm
  have hI : Module.Injective ℤ (ULift.{u} ℚ) :=
    (Module.Baer.of_divisible (ULift.{u} ℚ)).injective
  let h := Module.Injective.out f.toIntLinearMap hf r.toAddMonoidHom.toIntLinearMap
  let k : B →+ ℚ := AddEquiv.ulift.toAddMonoidHom.comp h.choose.toAddMonoidHom
  have hk (x : A) : k (f x) = e x := congrArg ULift.down (h.choose_spec x)
  apply AddEquiv.ofBijective (k.prod g)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hz : g x = 0 := congrArg Prod.snd hx
    obtain ⟨a, rfl⟩ := (hex x).mp hz
    have he : k (f a) = 0 := congrArg Prod.fst hx
    rw [hk] at he
    rw [(map_eq_zero_iff e e.injective).mp he, map_zero]
  · rintro ⟨q, c⟩
    obtain ⟨b, rfl⟩ := hg c
    refine ⟨f (e.symm (q - k b)) + b, ?_⟩
    rw [AddMonoidHom.prod_apply, map_add, map_add, hk, e.apply_symm_apply,
      sub_add_cancel, hex.apply_apply_eq_zero, zero_add]

abbrev extFromS : Ext.{0} AdelicQuotient (disc ℤ) 1 →+ Ext.{0} FiniteAdeles (disc ℤ) 1 :=
  (Ext.mk₀ adeleToS).precomp _ (zero_add 1)

abbrev extToQ : Ext.{0} FiniteAdeles (disc ℤ) 1 →+ Ext.{0} (disc ℚ) (disc ℤ) 1 :=
  (Ext.mk₀ adeleFromQ).precomp _ (zero_add 1)

lemma extFromS_injective : Function.Injective extFromS := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₃ adele_exact_q (disc ℤ) x hx
    (show 1+0 = 1 from rfl)
  obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective _ _).surjective u
  rw [← hu, rational_integer_hom.elim f 0, Ext.mk₀_zero, Ext.comp_zero]

lemma extToQ_surjective : Function.Surjective extToQ := by
  intro x
  exact Ext.contravariant_sequence_exact₁ adele_exact_q (disc ℤ) x
    (show 1+1 = 2 from rfl)
    ((presented_ext_high (tower_mono factorial_lower) (disc_solid ℤ) 0).elim _ _)

lemma extAdeles_exact : Function.Exact extFromS extToQ := by
  intro x
  constructor
  · exact fun hx => Ext.contravariant_sequence_exact₂ adele_exact_q (disc ℤ) x hx
  · rintro ⟨y,rfl⟩
    change (Ext.mk₀ adeleFromQ).comp
      ((Ext.mk₀ adeleToS).comp y (zero_add 1)) (zero_add 1) = 0
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, adele_qs, Ext.mk₀_zero,
      Ext.zero_comp]

def pointFromQ : (Fr Point ⟶ disc ℚ) →+ (Fr Point ⟶ FiniteAdeles) :=
  AddMonoidHom.mk' (fun x => x ≫ adeleFromQ) (by intro x y; rw [Preadditive.add_comp])

def pointToS : (Fr Point ⟶ FiniteAdeles) →+ (Fr Point ⟶ AdelicQuotient) :=
  AddMonoidHom.mk' (fun x => x ≫ adeleToS) (by intro x y; rw [Preadditive.add_comp])

lemma pointFromQ_injective : Function.Injective pointFromQ := by
  have h : Mono adeleFromQ := adele_exact_q.mono_f
  exact fun _ _ hx => (cancel_mono adeleFromQ).mp hx

lemma pointToS_surjective : Function.Surjective pointToS := by
  have h : Epi adeleToS := adele_exact_q.epi_g
  have hp := point_projective
  exact fun x => ⟨_, Projective.factorThru_comp x adeleToS⟩

lemma pointAdeles_exact : Function.Exact pointFromQ pointToS := by
  have h := adele_exact_q.mono_f
  intro x
  constructor
  · exact fun hx => ⟨_, adele_exact_q.exact.lift_f x hx⟩
  · rintro ⟨y,rfl⟩
    change (y ≫ adeleFromQ) ≫ adeleToS = 0
    rw [Category.assoc, adele_qs, comp_zero]

def adelePointSplit : (Fr Point ⟶ FiniteAdeles) ≃+ ℚ × (Fr Point ⟶ AdelicQuotient) :=
  splitRational pointFromQ pointToS (pointDiscrete ℚ) pointFromQ_injective
    pointAdeles_exact pointToS_surjective

def adeleExtSplit : Ext.{0} FiniteAdeles (disc ℤ) 1 ≃+
    ℚ × Ext.{0} (disc ℚ) (disc ℤ) 1 :=
  splitRational extFromS extToQ ext_adelic_quotient extFromS_injective
    extAdeles_exact extToQ_surjective

/-- An additive isomorphism using choices of retractions on the two
ordinary abelian groups. -/
def adeleInteger : Ext.{0} FiniteAdeles (disc ℤ) 1 ≃+ (Fr Point ⟶ FiniteAdeles) :=
  adeleExtSplit.trans
    (((AddEquiv.refl ℚ).prodCongr rationalInteger).trans adelePointSplit.symm)

end CondensedDeepExt
