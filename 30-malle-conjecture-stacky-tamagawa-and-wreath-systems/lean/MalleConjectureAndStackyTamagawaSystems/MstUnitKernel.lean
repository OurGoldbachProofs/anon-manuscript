import MalleConjectureAndStackyTamagawaSystems.MstKernelLift
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Index

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

theorem unitCount (m : ℕ) [NeZero m] : Nat.card (ZMod m)ˣ = m.totient := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

theorem primeReductionSize {p : ℕ} [Fact p.Prime] (k : ℕ) :
    Nat.card (ZMod.unitsMap (dvd_pow_self p (Nat.succ_ne_zero k))).ker = p ^ k := by
  let h := dvd_pow_self p (Nat.succ_ne_zero k)
  have hp : Nat.Prime p := Fact.out
  have e := Subgroup.card_eq_card_quotient_mul_card_subgroup (ZMod.unitsMap h).ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _
    (ZMod.unitsMap_surjective h)).toEquiv, unitCount, unitCount,
    Nat.totient_prime_pow_succ hp, Nat.totient_prime hp, mul_comm] at e
  exact Nat.eq_of_mul_eq_mul_left (by have := hp.one_lt; omega : 0 < p-1) e.symm

end MalleConjectureAndStackyTamagawaSystems
