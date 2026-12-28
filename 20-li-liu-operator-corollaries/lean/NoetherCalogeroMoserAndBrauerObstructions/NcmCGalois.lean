import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import NoetherCalogeroMoserAndBrauerObstructions.NcmCNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

open Polynomial IsCyclotomicExtension

variable (L : Type*) [Field L] [Algebra ℚ L]

/-- The cyclicity condition in Lenstra's criterion has a sharp cutoff. -/
theorem cyclicCyclotomicTwoPower (d : ℕ) [IsCyclotomicExtension {2 ^ d} ℚ L] :
    IsCyclic (L ≃ₐ[ℚ] L) ↔ d ≤ 2 := by
  let e := autEquivPow L (cyclotomic.irreducible_rat (n := 2 ^ d) (by positivity))
  rw [← ZMod.isCyclic_units_two_pow_iff d]
  constructor
  · intro h
    exact isCyclic_of_surjective e e.surjective
  · intro h
    exact isCyclic_of_surjective e.symm e.symm.surjective

theorem cyclotomicEightWall [IsCyclotomicExtension {8} ℚ L] :
    ¬ IsCyclic (L ≃ₐ[ℚ] L) ∧
    ∃ x ∈ Algebra.adjoin ℤ ({zeta 8 ℚ L} : Set L), Algebra.norm ℚ x = 2 :=
  ⟨fun h => (by decide : ¬ 3 ≤ 2) ((cyclicCyclotomicTwoPower L 3).mp h), eighthNormWitness L⟩

theorem eightDivisorWall (n : ℕ) [NeZero n] (h : 8 ∣ n)
    [IsCyclotomicExtension {n} ℚ L] :
    ¬ IsCyclic (L ≃ₐ[ℚ] L) := by
  intro hc
  let e := autEquivPow L (cyclotomic.irreducible_rat (n := n) (NeZero.pos n))
  have : IsCyclic (ZMod n)ˣ := isCyclic_of_surjective e e.surjective
  have h₈ : IsCyclic (ZMod 8)ˣ := isCyclic_of_surjective (ZMod.unitsMap h)
    (ZMod.unitsMap_surjective h)
  exact (by decide : ¬ 3 ≤ 2) ((ZMod.isCyclic_units_two_pow_iff 3).mp h₈)

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
