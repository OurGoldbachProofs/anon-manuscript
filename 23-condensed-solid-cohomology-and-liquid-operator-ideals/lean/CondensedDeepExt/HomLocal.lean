import CondensedDeepExt.CrtPrime
import CondensedDeepExt.HomLocalTarget

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
open scoped TensorProduct
namespace CondensedDeepExt

variable {p q : ℕ}

def localInteger (hp : 2 ≤ p) :
    Ext.{0} (LocalField p) (disc ℤ) 1 ≃+ Points (LocalField p) :=
  localExtLocalization hp primary_power

theorem local_integer (hp : 2 ≤ p) :
    PureExt (LocalField p) (disc ℤ) 1 (Points (LocalField p)) :=
  pure_one (local_integer_hom hp) (localInteger hp) (local_integer_high hp)

def localEnd (hp : 2 ≤ p) : (LocalField p ⟶ LocalField p) ≃+ Points (LocalField p) :=
  ((Ext.addEquiv₀.symm.trans (localRestriction hp (local_mul_iso hp) 0)).trans
     Ext.addEquiv₀).trans (adicLocalHom hp primary_power)

theorem local_self (hp : 2 ≤ p) :
    PureExt (LocalField p) (LocalField p) 0 (Points (LocalField p)) := by
  refine pure_zero (localEnd hp) ?_
  intro n
  have := adic_local_ext hp n
  exact (localRestriction hp (local_mul_iso hp) (n+1)).toEquiv.subsingleton

theorem local_coprime (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) :
    NullExt (LocalField p) (LocalField q) :=
  local_cross_orthogonal hp hq hc (primary_coprime hq hc) (local_coprime_iso hq hc)

theorem local_cross (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) :
    NullExt (LocalField p) (LocalField q) :=
  local_coprime hp.two_le hq.two_le ((Nat.coprime_primes hp hq).mpr h)

end CondensedDeepExt
