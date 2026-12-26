import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace PowerReciprocity
open scoped NumberTheorySymbols
open Finset
variable {p q : ℕ} [hp : Fact p.Prime]

/-- Supplementary law by counting the upper half of the doubled residues. -/
theorem twoSign (h : p ≠ 2) :
    legendreSym p 2 = (-1) ^ (p / 2 - p / 4) := by
  have hp2 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp.out).mpr h
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hpl := hp.out.two_le
    rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  rw [ZMod.gauss_lemma h (by simpa using h2 : ((2 : ℤ) : ZMod p) ≠ 0), Int.cast_ofNat]
  have hset : {x ∈ Ico 1 (p/2).succ | p/2 < ((2 : ZMod p) * ((x : ℕ) : ZMod p)).val} =
      Ico (p/4+1) (p/2).succ := by
    ext x
    rw [mem_filter, mem_Ico, mem_Ico]
    by_cases hx : x ≤ p/2
    · rw [← Nat.cast_two (R := ZMod p), ← Nat.cast_mul, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
    · omega
  rw [hset, Nat.card_Ico, Nat.succ_sub_succ_eq_sub]

theorem squareTwo (h : p ≠ 2) (hc : p % 8 = 1 ∨ p % 8 = 7) :
    IsSquare (2 : ZMod p) := by
  have ht := twoSign h
  rw [neg_one_pow_eq_pow_mod_two, show (p/2-p/4)%2=0 by omega, pow_zero] at ht
  by_contra hh
  have hl := (legendreSym.eq_neg_one_iff (p := p) (a := 2)).mpr (by simpa using hh)
  omega

theorem squareMinusTwo (h : p ≠ 2) (hc : p % 8 = 3) :
    IsSquare (-2 : ZMod p) := by
  have ht := legendreSym.at_neg h 2
  rw [twoSign h, neg_one_pow_eq_pow_mod_two, show (p/2-p/4)%2=1 by omega,
    pow_one, ZMod.χ₄_nat_eq_if_mod_four, ite_eq_right (by omega : p % 2 ≠ 0),
    ite_eq_right (by omega : p % 4 ≠ 1)] at ht
  by_contra hh
  have hl := (legendreSym.eq_neg_one_iff (p := p) (a := -2)).mpr (by simpa using hh)
  omega

theorem primeSwap [hq : Fact q.Prime] (h : p % 8 = 1) (ho : Odd q) :
    J(p | q) = J(q | p) := by
  by_cases he : p = q
  · rw [he]
  have hq2 := Nat.odd_iff.mp ho
  have h₁ : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hq.out.dvd_iff_eq hp.out.ne_one]
    exact Ne.symm he
  have h₂ : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_iff_eq hq.out.ne_one]
    exact he
  rw [← jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.legendreSym.to_jacobiSym,
    ZMod.eisenstein_lemma (by omega) (by omega) h₂,
    ZMod.eisenstein_lemma (by omega) hq2 h₁,
    neg_one_pow_eq_pow_mod_two]
  conv_rhs => rw [neg_one_pow_eq_pow_mod_two]
  have hsum := ZMod.sum_mul_div_add_sum_mul_div_eq_mul p q h₁
  have heven : (p/2*(q/2))%2=0 := by
    rw [Nat.mul_mod, show p/2%2=0 by omega, zero_mul]
    rfl
  congr 1
  omega

#print axioms twoSign
#print axioms squareTwo
#print axioms squareMinusTwo
#print axioms primeSwap
end PowerReciprocity
