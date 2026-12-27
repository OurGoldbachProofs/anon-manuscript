module
public import EffectiveModularCurvesAndIsogenies.InertiaNorms
public import EffectiveModularCurvesAndIsogenies.RamifiedLines

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
/-- Trace of the powers of a two-dimensional Frobenius with trace t and
    determinant m, before reduction. -/
def frobeniusTrace (t m : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => t
  | i+2 => t*frobeniusTrace t m (i+1) - m*frobeniusTrace t m i

theorem trace_powers {R : Type*} [CommRing R] (a b : R) (t m : ℤ)
    (sum : a+b = t) (det : a*b = m) (k : ℕ) :
    (frobeniusTrace t m k : R) = a^k+b^k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [frobeniusTrace]
  | one => simpa [frobeniusTrace] using sum.symm
  | more i h₁ h₂ =>
    rw [frobeniusTrace, Int.cast_sub, Int.cast_mul, Int.cast_mul, h₁, h₂, ← sum, ← det]
    ring

theorem signed_multiplicative_prime {p q : ℕ} (hq : 1 < q) (a ε : ZMod p)
    (hs : ε^2 = 1) (h : a = ε ∨ a = ε*q) (typeTwo : a^12 = (q:ZMod p)^6)
    (unit : IsUnit (q : ZMod p)) : p ∣ q^6-1 ∧ p < q^6 := by
  have e : (q:ZMod p)^6 = 1 := by
    rcases signed_bad_reduction a (q:ZMod p) ε hs h with h₁ | h₁
    · exact typeTwo.symm.trans h₁
    · rw [show (q:ZMod p)^12 = (q:ZMod p)^6*(q:ZMod p)^6 by ring] at h₁
      apply (unit.pow 6).mul_left_cancel
      rw [mul_one]
      exact h₁.symm.trans typeTwo
  have hq' : 1 < q^6 := one_lt_pow₀ hq (by decide)
  have hd : p ∣ q^6-1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hq'.le, Nat.cast_pow, Nat.cast_one, e, sub_self]
  exact ⟨hd,lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd) (by omega)⟩

/-- An additive place after an extension on which the two roots are known.
    k is allowed to depend on the residue degree f, but f*k must be twelve. -/
theorem potential_good_prime {p f k : ℕ} (t Q : ℤ) (a b : ZMod p)
    (hf : f*k = 12) (sum : a^f+b^f = t) (det : a*b = Q)
    (ha : a^12 = (Q:ZMod p)^6) (hb : b^12 = (Q:ZMod p)^6)
    (nz : frobeniusTrace t (Q^f) k ≠ 2*Q^6) :
    p ∣ (frobeniusTrace t (Q^f) k - 2*Q^6).natAbs ∧
    p ≤ (frobeniusTrace t (Q^f) k - 2*Q^6).natAbs := by
  have hdet : a^f*b^f = ((Q^f:ℤ):ZMod p) := by rw [← mul_pow, det, Int.cast_pow]
  have h : (p:ℤ) ∣ frobeniusTrace t (Q^f) k - 2*Q^6 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, trace_powers _ _ _ _ sum hdet,
      ← pow_mul, ← pow_mul, hf, ha, hb, Int.cast_mul, Int.cast_pow]
    push_cast
    ring
  have hd := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_natCast] at hd
  exact ⟨hd,Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr nz)) hd⟩

theorem trace_zero_exception (Q : ℤ) : frobeniusTrace 0 Q 12 = 2*Q^6 := by
  simp [frobeniusTrace]
  ring

theorem rational_nonsquare_two (x : ℚ) : x^2 ≠ 2 := by
  intro h
  have e : IsSquare ((2:ℕ):ℚ) := ⟨x, by norm_num; rw [← sq,h]⟩
  have s := Rat.isSquare_natCast_iff.mp e
  exact (by decide +kernel : ¬ IsSquare (2:ℕ)) s

/-- On y² = x³ - 4x² + 2x the only rational root is zero.
    The duplication numerator never vanishes at a rational abscissa. -/
theorem discriminant_eight_test (x : ℚ) :
    (x^3 - 4*x^2 + 2*x = 0 ↔ x = 0) ∧
    (3*x^2-8*x+2)^2 - 4*(x^3-4*x^2+2*x)*(2*x-4) ≠ 0 := by
  constructor
  · rw [show x^3 - 4*x^2 + 2*x = x*((x-2)^2-2) by ring, mul_eq_zero, sub_eq_zero]
    simp [rational_nonsquare_two]
  · rw [show (3*x^2-8*x+2)^2 - 4*(x^3-4*x^2+2*x)*(2*x-4) = (x^2-2)^2 by ring]
    exact pow_ne_zero 2 (sub_ne_zero.mpr (rational_nonsquare_two x))

#print axioms trace_powers
#print axioms signed_multiplicative_prime
#print axioms potential_good_prime
#print axioms trace_zero_exception
#print axioms rational_nonsquare_two
#print axioms discriminant_eight_test
end EffectiveModularCurvesAndIsogenies
