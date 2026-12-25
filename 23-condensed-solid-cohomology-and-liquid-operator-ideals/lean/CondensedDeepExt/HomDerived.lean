import CondensedDeepExt.HomConcentration
import CondensedDeepExt.HomScale

noncomputable section
open CategoryTheory CategoryTheory.Limits
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
namespace CondensedDeepExt

/-- The first row also works against any light condensed abelian group. -/
theorem integer_derived (Y : LightCondAb) : SingleHom (disc ℤ) Y 0 (Points Y) :=
  (integer_row Y).single

theorem integer_derived_row :
    SingleHom (disc ℤ) (disc ℤ) 0 (ULift.{1} ℤ) ∧
    SingleHom (disc ℤ) ProfiniteIntegers 0 (Points ProfiniteIntegers) ∧
    SingleHom (disc ℤ) (disc ℚ) 0 (ULift.{1} ℚ) ∧
    SingleHom (disc ℤ) FiniteAdeles 0 (Points FiniteAdeles) ∧
    SingleHom (disc ℤ) AdelicQuotient 0 (Points AdelicQuotient) :=
  ⟨(pure_zero ((pointSections _).trans (pointDiscrete ℤ)) (integerExt _)).small,
   integer_derived _, (pure_zero ((pointSections _).trans (pointDiscrete ℚ)) (integerExt _)).small,
   integer_derived _, integer_derived _⟩

theorem profinite_derived_row :
    SingleHom ProfiniteIntegers (disc ℤ) 1 (ULift.{1} RatModInt) ∧
    SingleHom ProfiniteIntegers ProfiniteIntegers 0 (Points ProfiniteIntegers) ∧
    IsZero (derivedHom ProfiniteIntegers (disc ℚ)) ∧
    SingleHom ProfiniteIntegers FiniteAdeles 0 (Points FiniteAdeles) ∧
    SingleHom ProfiniteIntegers AdelicQuotient 0 (Points FiniteAdeles) := by
  obtain ⟨a,b,c,d,e⟩ := profinite_row
  exact ⟨a.small,b.single,c.vanishes,d.single,e.single⟩

theorem rational_derived_row :
    SingleHom (disc ℚ) (disc ℤ) 1 (Points AdelicQuotient) ∧
    IsZero (derivedHom (disc ℚ) ProfiniteIntegers) ∧
    SingleHom (disc ℚ) (disc ℚ) 0 (ULift.{1} ℚ) ∧
    SingleHom (disc ℚ) FiniteAdeles 0 (Points FiniteAdeles) ∧
    SingleHom (disc ℚ) AdelicQuotient 0 (Points AdelicQuotient) := by
  obtain ⟨a,b,c,d,e⟩ := rational_row
  exact ⟨a.single,b.vanishes,c.small,d.single,e.single⟩

theorem adele_derived_row :
    SingleHom FiniteAdeles (disc ℤ) 1 (Points FiniteAdeles) ∧
    IsZero (derivedHom FiniteAdeles ProfiniteIntegers) ∧
    IsZero (derivedHom FiniteAdeles (disc ℚ)) ∧
    SingleHom FiniteAdeles FiniteAdeles 0 (Points FiniteAdeles) ∧
    SingleHom FiniteAdeles AdelicQuotient 0 (Points FiniteAdeles) := by
  obtain ⟨a,b,c,d,e⟩ := adele_row
  exact ⟨a.single,b.vanishes,c.vanishes,d.single,e.single⟩

theorem quotient_derived_row :
    SingleHom AdelicQuotient (disc ℤ) 1 (ULift.{1} ℚ) ∧
    IsZero (derivedHom AdelicQuotient ProfiniteIntegers) ∧
    SingleHom AdelicQuotient (disc ℚ) 1 (ULift.{1} ℚ) ∧
    IsZero (derivedHom AdelicQuotient FiniteAdeles) ∧
    SingleHom AdelicQuotient AdelicQuotient 0 (ULift.{1} ℚ) := by
  obtain ⟨a,b,c,d,e⟩ := quotient_row
  exact ⟨a.small,b.vanishes,c.small,d.vanishes,e.small⟩

variable {p q : ℕ}

theorem local_derived_integer (hp : Nat.Prime p) :
    SingleHom (LocalField p) (disc ℤ) 1 (Points (LocalField p)) :=
  (local_integer hp.two_le).single

theorem local_derived_self (hp : Nat.Prime p) :
    SingleHom (LocalField p) (LocalField p) 0 (Points (LocalField p)) :=
  (local_self hp.two_le).single

theorem local_derived_cross (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) :
    IsZero (derivedHom (LocalField p) (LocalField q)) :=
  (local_cross hp hq h).vanishes

end CondensedDeepExt
