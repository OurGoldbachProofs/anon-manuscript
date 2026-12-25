import CondensedDeepExt.CrtAdeleExt
import CondensedDeepExt.HomAdele

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
open scoped TensorProduct
namespace CondensedDeepExt

/-- Cohomology specification for a single nonzero degree of external RHom. -/
def PureExt (X Y : LightCondAb) (k : ℕ) (A : Type*) [AddCommGroup A] : Prop :=
  Nonempty (Ext.{0} X Y k ≃+ A) ∧ ∀ i, i ≠ k → Subsingleton (Ext.{0} X Y i)

def NullExt (X Y : LightCondAb) : Prop := ∀ i, Subsingleton (Ext.{0} X Y i)

variable {X Y : LightCondAb} {A : Type*} [AddCommGroup A]

lemma pure_zero (e : (X ⟶ Y) ≃+ A)
    (h : ∀ n, Subsingleton (Ext.{0} X Y (n+1))) : PureExt X Y 0 A := by
  refine ⟨⟨Ext.addEquiv₀.trans e⟩, ?_⟩
  rintro (_ | n) hn
  · exact False.elim (hn rfl)
  · exact h n

lemma pure_one (h : Subsingleton (X ⟶ Y)) (e : Ext.{0} X Y 1 ≃+ A)
    (hh : ∀ n, Subsingleton (Ext.{0} X Y (n+2))) : PureExt X Y 1 A := by
  refine ⟨⟨e⟩, fun n hn => ?_⟩
  match n with
  | 0 => exact zero_degree h
  | 1 => exact False.elim (hn rfl)
  | n+2 => exact hh n

lemma pure_move {X' Y' : LightCondAb} (e : ∀ n, Ext.{0} X Y n ≃+ Ext.{0} X' Y' n) {k : ℕ}
    (h : PureExt X' Y' k A) : PureExt X Y k A := by
  obtain ⟨⟨f⟩,ha⟩ := h
  refine ⟨⟨(e k).trans f⟩, fun n hn => ?_⟩
  have := ha n hn
  exact (e n).toEquiv.subsingleton

abbrev Points (M : LightCondAb) := Fr Point ⟶ M

theorem integer_row (Y : LightCondAb) : PureExt (disc ℤ) Y 0 (Points Y) :=
  pure_zero (pointSections Y) (integerExt Y)

theorem profinite_adele : PureExt ProfiniteIntegers FiniteAdeles 0 (Points FiniteAdeles) := by
  apply pure_move profiniteAdeleGraded
  apply pure_zero (pointHom _)
  have := unit_projective
  exact Ext.subsingleton_of_projective _ _

theorem profinite_quotient : PureExt ProfiniteIntegers AdelicQuotient 0 (Points FiniteAdeles) :=
  pure_move profiniteQuotientGraded profinite_adele

theorem profinite_row :
    PureExt ProfiniteIntegers (disc ℤ) 1 RatModInt ∧
    PureExt ProfiniteIntegers ProfiniteIntegers 0 (Points ProfiniteIntegers) ∧
    NullExt ProfiniteIntegers (disc ℚ) ∧
    PureExt ProfiniteIntegers FiniteAdeles 0 (Points FiniteAdeles) ∧
    PureExt ProfiniteIntegers AdelicQuotient 0 (Points FiniteAdeles) :=
  ⟨pure_one (hom_completion_zero factorial_lower) ext_profinite_integers
    (presented_ext_high (radix_mono factorial_lower) (disc_solid ℤ)),
   pure_zero profiniteEnd profiniteSelfExt, profinite_rational_ext, profinite_adele,
   profinite_quotient⟩

theorem rational_row :
    PureExt (disc ℚ) (disc ℤ) 1 (Points AdelicQuotient) ∧
    NullExt (disc ℚ) ProfiniteIntegers ∧
    PureExt (disc ℚ) (disc ℚ) 0 ℚ ∧
    PureExt (disc ℚ) FiniteAdeles 0 (Points FiniteAdeles) ∧
    PureExt (disc ℚ) AdelicQuotient 0 (Points AdelicQuotient) := by
  refine ⟨pure_one rational_integer_hom rationalInteger (rational_high _), ?_,
    pure_zero ((rationalHom rational_scalable).trans (pointDiscrete ℚ))
      (rationalExt rational_scalable),
    pure_zero (rationalHom adele_scalable) (rationalExt adele_scalable),
    pure_zero (rationalHom quotient_scalable) (rationalExt quotient_scalable)⟩
  rintro (_|n)
  · exact zero_degree (rational_completion_hom factorial_lower)
  · exact rational_completion_ext factorial_lower n

theorem adele_row :
    PureExt FiniteAdeles (disc ℤ) 1 (Points FiniteAdeles) ∧
    NullExt FiniteAdeles ProfiniteIntegers ∧
    NullExt FiniteAdeles (disc ℚ) ∧
    PureExt FiniteAdeles FiniteAdeles 0 (Points FiniteAdeles) ∧
    PureExt FiniteAdeles AdelicQuotient 0 (Points FiniteAdeles) := by
  refine ⟨pure_one adele_integer_hom adeleInteger adele_integer_high,
    adele_completion_orthogonal factorial_lower, ?_,
    pure_move (adeleRestriction adele_scalable) profinite_adele,
    pure_move (adeleRestriction quotient_scalable) profinite_quotient⟩
  intro i
  have := profinite_rational_ext i
  exact (adeleRestriction rational_scalable i).toEquiv.subsingleton

theorem quotient_row :
    PureExt AdelicQuotient (disc ℤ) 1 ℚ ∧
    NullExt AdelicQuotient ProfiniteIntegers ∧
    PureExt AdelicQuotient (disc ℚ) 1 ℚ ∧
    NullExt AdelicQuotient FiniteAdeles ∧
    PureExt AdelicQuotient AdelicQuotient 0 ℚ :=
  ⟨pure_one (hom_circle_zero _ _) ext_adelic_quotient
    (presented_ext_high (tower_mono factorial_lower) (disc_solid ℤ)),
   quotient_completion_orthogonal factorial_lower,
   pure_one (hom_circle_zero _ _) quotientRational
    (presented_ext_high (tower_mono factorial_lower) (disc_solid ℚ)),
   quotient_adele_orthogonal, pure_zero (quotientHom factorial_lower) quotientSelfExt⟩

end CondensedDeepExt
