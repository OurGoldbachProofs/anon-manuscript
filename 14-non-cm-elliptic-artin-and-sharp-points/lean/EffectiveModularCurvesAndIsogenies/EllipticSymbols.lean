module
public import EffectiveModularCurvesAndIsogenies.LevelFactors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
open ZMod

theorem symbol_two {p : ℕ} (hp : p.Prime) :
    (rootsTwo p : ℤ) = 1 + χ₄ p := by
  rw [χ₄_nat_eq_if_mod_four]
  unfold rootsTwo
  rcases hp.eq_two_or_odd with rfl | h
  · norm_num
  · split_ifs <;> omega

theorem symbol_minus_four {p : ℕ} [hp : Fact p.Prime] :
    (rootsTwo p : ℤ) = 1 + legendreSym p (-4) := by
  by_cases h : p = 2
  · subst p
    have he : legendreSym 2 (-4) = 0 := (legendreSym.eq_zero_iff 2 _).mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by norm_num))
    rw [he]
    rfl
  have h₂ : ((2 : ℤ) : ZMod p) ≠ 0 := by
    norm_cast
    exact_mod_cast ZMod.prime_ne_zero p 2 h
  rw [legendreSym.at_neg h 4, show (4 : ℤ) = 2^2 by decide, legendreSym.sq_one' p h₂,
    mul_one]
  exact symbol_two hp.out

theorem symbol_three {p : ℕ} (hp : p.Prime) :
    (rootsThree p : ℤ) = 1 + legendreSym 3 p := by
  rw [legendreSym.mod, ← Int.natCast_mod]
  have h : legendreSym 3 2 = -1 := by norm_num
  unfold rootsThree
  have h₃ : p%3 = 0 ↔ p = 3 := by
    constructor
    · intro e
      have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_iff_mod_eq_zero.mpr e)
      omega
    · rintro rfl
      decide
  rcases (show p%3 = 0 ∨ p%3 = 1 ∨ p%3 = 2 by omega) with a|a|a
  · rw [a,h₃.mp a]
    norm_num
  · rw [a]
    simp [show p ≠ 3 by omega]
  · rw [a]
    norm_num [show p ≠ 3 by omega, h]

/-- At the dyadic prime the Kronecker factor is inert. -/
theorem symbol_minus_three {p : ℕ} [hp : Fact p.Prime] (ho : p ≠ 2) :
    (rootsThree p : ℤ) = 1 + legendreSym p (-3) := by
  rw [symbol_three hp.out, legendreSym.at_neg ho, χ₄_eq_neg_one_pow
    (hp.out.eq_two_or_odd.resolve_left ho), legendreSym.quadratic_reciprocity' ho
      (by decide : 3 ≠ 2)]
  norm_num

theorem dyadic_three : rootsThree 2 = 0 ∧ ∀ x : ZMod 2, x^2+x+1 ≠ 0 := by
  decide +kernel

theorem ramified_stops :
    (∀ x : ZMod 4, x^2+1 ≠ 0) ∧ (∀ x : ZMod 9, x^2+x+1 ≠ 0) := by
  decide +kernel

#print axioms symbol_two
#print axioms symbol_minus_four
#print axioms symbol_three
#print axioms symbol_minus_three
#print axioms dyadic_three
#print axioms ramified_stops
end EffectiveModularCurvesAndIsogenies
