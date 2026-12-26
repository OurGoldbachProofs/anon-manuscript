module

public import GRHDeep.LogLSymbol

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex.IQ
noncomputable section
open GRHDeep

variable {d : ℕ} [NeZero d]

/-- Jacobi symbol in the numerator, extended by zero at nonunits. -/
def jacobiCharacter (d : ℕ) [NeZero d] : DirichletCharacter ℂ d where
  toFun := fun z => (jacobiSym z.val d : ℂ)
  map_one' := by
    change (jacobiSym (↑(1 : ZMod d).val) d : ℂ) = 1
    rw [← Int.cast_one (R := ZMod d), ZMod.val_intCast, ← jacobiSym.mod_left,
      jacobiSym.one_left, Int.cast_one]
  map_mul' := by
    intro a b
    change (jacobiSym (↑(a*b).val) d : ℂ) = (jacobiSym a.val d : ℂ) * jacobiSym b.val d
    have he : a*b = (((a.val:ℤ)*b.val:ℤ) : ZMod d) := by simp
    rw [he, ZMod.val_intCast, ← jacobiSym.mod_left, jacobiSym.mul_left, Int.cast_mul]
  map_nonunit' := by
    intro a ha
    change (jacobiSym (a.val:ℤ) d : ℂ) = 0
    have h : Int.gcd (a.val:ℤ) d ≠ 1 := by
      rw [Int.gcd_natCast_natCast]
      intro he
      exact ha (by simpa using (ZMod.isUnit_iff_coprime a.val d).mpr he)
    rw [jacobiSym.eq_zero_iff_not_coprime.mpr h, Int.cast_zero]

theorem jacobiCharacter_int (n : ℤ) :
    jacobiCharacter d n = (jacobiSym n d : ℂ) := by
  change (jacobiSym (↑(n : ZMod d).val) d : ℂ) = _
  rw [ZMod.val_intCast, ← jacobiSym.mod_left]

theorem jacobiCharacter_odd (hm : d % 4 = 3) :
    jacobiCharacter d ≠ 1 ∧
      ∀ p : ℕ, p.Prime → jacobiCharacter d p = (primeSymbol (-(d:ℤ)) p : ℂ) := by
  have ho : Odd d := Nat.odd_iff.mpr (by omega)
  constructor
  · intro h
    have he := jacobiCharacter_int (d := d) (-1)
    rw [h, Int.cast_neg, Int.cast_one, MulChar.one_apply (isUnit_one.neg),
      jacobiSym.at_neg_one ho, ZMod.χ₄_nat_three_mod_four hm] at he
    norm_num at he
  · intro p hp
    rw [← Int.cast_natCast (R := ZMod d), jacobiCharacter_int, primeSymbol]
    rcases eq_or_ne p 2 with rfl | h
    · rw [ite_eq_left rfl, Nat.cast_ofNat, jacobiSym.at_two ho,
        Int.cast_neg, Int.cast_natCast, neg_eq_neg_one_mul, map_mul,
        show ZMod.χ₈ (-1) = 1 from rfl, one_mul]
    · have hop := hp.odd_of_ne_two h
      rw [ite_eq_right h, jacobiSym.quadratic_reciprocity' hop ho, qrSign,
        ZMod.χ₄_nat_three_mod_four hm, jacobiSym.at_neg_one hop, jacobiSym.neg _ hop]

/-- At the odd denominator 4m−1 the Jacobi symbol of 4m is one. -/
theorem negative_witness (m : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, Odd n ∧ jacobiSym (-(m:ℤ)) n = -1 := by
  let n := 4*m-1
  have hn : 1 < n := by unfold n; omega
  have ho : Odd n := Nat.odd_iff.mpr (by unfold n; omega)
  have he : jacobiSym (4 * (m:ℤ)) n = jacobiSym 1 n := by
    apply jacobiSym.mod_left'
    rw [show (4:ℤ)*m = 1 + (n:ℤ) by unfold n; omega, Int.add_emod_right]
  rw [jacobiSym.mul_left, jacobiSym.at_four ho, one_mul, jacobiSym.one_left] at he
  exact ⟨n,ho,by rw [jacobiSym.neg _ ho, he, mul_one,
    ZMod.χ₄_nat_three_mod_four (by unfold n; omega)]⟩

theorem even_character (m : ℕ) (hm : 0 < m) :
    ∃ χ : DirichletCharacter ℂ (4*m), χ ≠ 1 ∧
      ∀ p : ℕ, p.Prime → χ p = (primeSymbol (-(↑(4*m:ℕ):ℤ)) p : ℂ) := by
  have hn : (-(m:ℤ)).natAbs = m := by simp
  have : NeZero (4 * (-(m:ℤ)).natAbs) := ⟨by rw [hn]; positivity⟩
  obtain ⟨n,ho,he⟩ := negative_witness m hm
  suffices ∃ χ : DirichletCharacter ℂ (4 * (-(m:ℤ)).natAbs), χ ≠ 1 ∧
      ∀ p : ℕ, p.Prime → χ p = (primeSymbol (-(↑(4*m:ℕ):ℤ)) p : ℂ) by
    rw [hn] at this
    exact this
  refine ⟨Symbol.character (-(m:ℤ)),Symbol.nonprincipal_of_negative _ ho he,?_⟩
  intro p hp
  rw [Symbol.character_nat, Symbol.oddValue, primeSymbol]
  rcases eq_or_ne p 2 with rfl | h
  · rw [ite_eq_right (by decide : ¬Odd (2:ℕ)), ite_eq_left rfl,
      ZMod.χ₈_int_eq_if_mod_eight, ite_eq_left (by omega), Int.cast_zero]
  · have hop := hp.odd_of_ne_two h
    rw [ite_eq_left hop, ite_eq_right h, show -(↑(4*m:ℕ):ℤ) = 4 * (-(m:ℤ)) by push_cast; ring,
      jacobiSym.mul_left, jacobiSym.at_four hop, one_mul]

/-- Kronecker values on primes for every negative discriminant. No
squarefreeness is required, and the modulus is the absolute discriminant. -/
theorem character_exists {d : ℕ} [NeZero d] (hd : 2 ≤ d) (hm : d % 4 = 0 ∨ d % 4 = 3) :
    ∃ χ : DirichletCharacter ℂ d, χ ≠ 1 ∧
      ∀ p : ℕ, p.Prime → χ p = (primeSymbol (-(d:ℤ)) p : ℂ) := by
  rcases hm with he | he
  · obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero he
    exact even_character m (by omega)
  · exact ⟨jacobiCharacter d,jacobiCharacter_odd he⟩

/-- Complete the square when two is invertible. -/
theorem roots_odd (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a b : ℤ) :
    (Nat.card {x : ZMod p // x*x = (a:ZMod p) + b*x} : ℤ) =
      1 + jacobiSym (b*b + 4*a) p := by
  have ho := (@Fact.out p.Prime _).odd_of_ne_two hp
  have h2 : (2:ZMod p) ≠ 0 := by
    simpa using ((ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr ho)).ne_zero
  have h4 : (4:ZMod p) ≠ 0 := by
    rw [show (4:ZMod p) = 2*2 by ring]
    exact mul_ne_zero h2 h2
  let D := b*b+4*a
  have h : {x : ZMod p // x*x = (a:ZMod p) + b*x} ≃ {x : ZMod p // x^2 = (D:ZMod p)} := by
    refine Equiv.subtypeEquiv ((Equiv.mulLeft₀ 2 h2).trans (Equiv.subRight (b:ZMod p))) ?_
    intro x
    change x*x = _ ↔ (2*x - b)^2 = (D:ZMod p)
    have he : (2*x - b)^2 - (D:ZMod p) = 4 * (x*x - (a + b*x)) := by
      unfold D
      push_cast
      ring
    rw [← sub_eq_zero, ← sub_eq_zero (a := (2*x - b)^2), he, mul_eq_zero, or_iff_right h4]
  have hs := legendreSym.card_sqrts p hp D
  rw [Set.toFinset_card, jacobiSym.legendreSym.to_jacobiSym, add_comm] at hs
  rw [Nat.card_congr h, Nat.card_eq_fintype_card]
  exact hs

/-- The two-adic supplementary law is a finite identity modulo eight. -/
theorem roots_two (a b : ℤ) :
    (Nat.card {x : ZMod 2 // x*x = (a:ZMod 2) + b*x} : ℤ) =
      1 + ZMod.χ₈ (↑(b*b + 4*a):ZMod 8) := by
  have h : ∀ u v : ZMod 8,
      (Fintype.card {x : ZMod 2 // x*x = ZMod.cast u + ZMod.cast v*x} : ℤ) =
        1 + ZMod.χ₈ (v*v + 4*u) := by decide +kernel
  specialize h a b
  rw [ZMod.cast_intCast (by decide : 2 ∣ 8), ZMod.cast_intCast (by decide : 2 ∣ 8)] at h
  rw [Nat.card_eq_fintype_card]
  push_cast
  exact h

/-- Local root multiplicity for a quadratic integral basis, including
ramified primes and the prime two. -/
theorem roots_count (p : ℕ) [Fact p.Prime] (a b : ℤ) :
    (Nat.card {x : ZMod p // x*x = (a:ZMod p) + b*x} : ℂ) =
      1 + (primeSymbol (b*b + 4*a) p : ℂ) := by
  suffices (Nat.card {x : ZMod p // x*x = (a:ZMod p) + b*x} : ℤ) =
      1 + primeSymbol (b*b + 4*a) p by exact_mod_cast this
  rcases eq_or_ne p 2 with rfl | hp
  · exact roots_two a b
  · rw [primeSymbol, ite_eq_right hp]
    exact roots_odd p hp a b

end
end GRHApex.IQ
