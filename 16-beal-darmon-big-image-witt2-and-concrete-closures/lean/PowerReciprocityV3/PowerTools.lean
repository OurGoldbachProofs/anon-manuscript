import PowerReciprocityV3.QuarticDescent
import Mathlib.NumberTheory.LucasPrimality

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace PowerReciprocity

theorem eighthRootAtOddPrime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ z : ZMod p, z ^ 8 = 2 ^ 4 := by
  have hh := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : Nat.Prime p)).mpr hp
  by_cases h : p % 8 = 1 ∨ p % 8 = 7
  · obtain ⟨x,hx⟩ := squareTwo hp h
    refine ⟨x, ?_⟩
    rw [show 8 = 2*4 from rfl, pow_mul, sq x, ← hx]
  · by_cases h3 : p % 8 = 3
    · obtain ⟨x,hx⟩ := squareMinusTwo hp h3
      refine ⟨x, ?_⟩
      rw [show 8 = 2*4 from rfl, pow_mul, sq x, ← hx, show 4 = 2*2 from rfl, pow_mul, neg_sq, ← pow_mul]
    have h5 : p % 8 = 5 := by omega
    have hu : (2 : ZMod p) ≠ 0 := by
      have hl : 2 < p := by omega
      rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hl
    have hm := ZMod.pow_card_sub_one_eq_one hu
    refine ⟨(2 : ZMod p) ^ (p / 8 + 1), ?_⟩
    rw [← pow_mul, show (p / 8 + 1)*8 = p - 1 + 4 by omega, pow_add, hm, one_mul]

theorem allTwoPowerOddResidue (t : ℕ) (ht : 3 ≤ t) {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ z : ZMod p, z ^ (2 ^ t) = 2 ^ (2 ^ (t-1)) := by
  obtain ⟨z,hz⟩ := eighthRootAtOddPrime hp
  refine ⟨z, ?_⟩
  have ha : 2^t = 8 * 2^(t-3) := by
    rw [show 8 = 2^3 from rfl, ← pow_add, Nat.add_sub_of_le ht]
  have hb : 2^(t-1) = 4 * 2^(t-3) := by
    rw [show 4 = 2^2 from rfl, ← pow_add, show 2 + (t-3) = t-1 by omega]
  rw [ha, hb, pow_mul, hz, pow_mul]

theorem fourthPowerCounterexample :
    ¬ ∃ z : ZMod 5, z ^ (2^2 : ℕ) = 2 ^ (2^(2-1) : ℕ) := by decide +kernel

/-- Binary modular powers. Each level reduces before the next squaring. -/
def residueStep (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
    let y := residueStep m a k (n/2)
    (y*y*(a^(n%2))) % m

theorem residueStep_correct (m a : ℕ) {k n : ℕ} (h : n < 2^k) :
    a^n ≡ residueStep m a k n [MOD m] := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    rw [show n = 0 by omega, pow_zero, residueStep]
  | succ k ih =>
    rw [pow_succ] at h
    have hi := ih (n := n/2) (by omega)
    have he := (hi.mul hi).mul_right (a^(n%2))
    rw [← pow_add, ← pow_add, show n/2+n/2+n%2=n by omega] at he
    exact he.trans (Nat.mod_modEq _ _).symm

theorem toField {m a n b : ℕ} (h : a^n ≡ b [MOD m]) :
    (a : ZMod m)^n = b := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
  exact h

theorem toPowerSign {P c n : ℕ}
    (h : ((P-1)*c^(n-1))^((P-1)/(2*n)) ≡ P-1 [MOD P])
    (hp : 2 < P) : powerSign P 1 c n P = -1 := by
  have hm : ((((P : ℤ) - ↑(1:ℕ)) * (c:ℤ)^(n-1)) ^ ((P-1)/(2*n))) ≡
      ↑(P-1:ℕ) [ZMOD ↑P] := by
    have hc := (Int.natCast_modEq_iff.mpr h)
    push_cast [Nat.cast_sub (show 1 ≤ P by omega)] at hc ⊢
    exact hc
  apply ite_eq_right
  intro he
  have hz : (P-1 : ℕ) ≡ 1 [MOD P] := Int.natCast_modEq_iff.mp (hm.symm.trans he)
  unfold Nat.ModEq at hz
  rw [Nat.mod_eq_of_lt (by omega : P-1 < P), Nat.mod_eq_of_lt (by omega : 1 < P)] at hz
  omega

#print axioms eighthRootAtOddPrime
#print axioms allTwoPowerOddResidue
#print axioms fourthPowerCounterexample
#print axioms residueStep_correct
#print axioms toField
#print axioms toPowerSign
end PowerReciprocity
