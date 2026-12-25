import PowerReciprocityV2.OddLogs
import PowerReciprocityV2.OddWild
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace OddHilbert

variable {p : ℕ}

theorem fieldPowerInjective (F : Type*) [Field F] [Fintype F] (hp : p ≠ 0)
    (hc : p.Coprime (Fintype.card F - 1)) : Function.Injective (fun x : F => x^p) := by
  classical
  intro x y he
  change x^p = y^p at he
  by_cases hx : x = 0
  · rw [hx, zero_pow hp] at he
    exact hx.trans (eq_zero_of_pow_eq_zero he.symm).symm
  by_cases hy : y = 0
  · rw [hy, zero_pow hp] at he
    exact (eq_zero_of_pow_eq_zero he).trans hy.symm
  have hu : (Nat.card Fˣ).Coprime p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
    exact hc.symm
  have H : Units.mk0 x hx = Units.mk0 y hy := by
    apply hu.pow_left_bijective.injective
    exact Units.ext (by simpa using he)
  exact congrArg Units.val H

theorem leftRoot {a : Entry} {A : ℕ} (hp : p.Prime) (hq : a.q.Prime)
    (ha : valid p A a) (hc : p.Coprime (a.q - 1))
    {u : ℕ} (hu : u^p % a.q = A % a.q) : u % a.q = a.t := by
  have : Fact a.q.Prime := ⟨hq⟩
  have ht := ha.2.2.1
  have he : ((u^p : ℕ) : ZMod a.q) = ((a.t^p : ℕ) : ZMod a.q) :=
    (CharP.natCast_eq_natCast _ a.q).mpr (hu.trans ha.2.2.2.1.symm)
  rw [Nat.cast_pow, Nat.cast_pow] at he
  have hi := fieldPowerInjective (ZMod a.q) hp.ne_zero (by rw [ZMod.card]; exact hc)
  exact Eq.trans ((CharP.natCast_eq_natCast _ a.q).mp (hi he)) (Nat.mod_eq_of_lt ht)

/-- A finite calculation independent of the coefficient prime. -/
abbrev singleClass (p : ℕ) : Prop :=
  p.Prime ∧ guard p 2 2 ∧ 2^(p-1) % (p*p) ≠ 1 % (p*p) ∧
    ∀ i ∈ List.range (p*p), wild p 2 2 i 1 → p ∣ i

theorem transferGuard {q : ℕ} (hc : singleClass p)
    (hq : q^(p-1) ≡ 2^(p-1) [MOD p*p]) : guard p 2 q := by
  obtain ⟨_, h, hne, _⟩ := hc
  intro i hi
  obtain ⟨h₀, h₁, h₂⟩ := h i hi
  refine ⟨h₀, ?_, h₂⟩
  intro he
  change q*i^p ≡ 1 [MOD p*p] at he
  rcases h₂ with h₂ | ⟨_,h₂⟩
  · change i^p ≡ 0 [MOD p*p] at h₂
    have ha := h₂.mul_left q
    have hb := h₂.mul_left 2
    rw [mul_zero] at ha hb
    exact h₁ (hb.trans (ha.symm.trans he))
  · change (i^p)^(p-1) ≡ 1 [MOD p*p] at h₂
    have ha := he.pow (p-1)
    rw [mul_pow, one_pow] at ha
    have hb := hq.mul h₂
    rw [mul_one] at hb
    exact hne (hb.symm.trans ha)

def forced (p q : ℕ) : Prop :=
  ∀ x y z : ℤ, IsCoprime x y → x^p - (2:ℕ)*y^p = q*z^p →
    IsUnit (y : ZMod (p*p)) ∧ IsUnit (z : ZMod (p*p)) ∧ (p : ℤ) ∣ x

theorem forceZero {q : ℕ} (hc : singleClass p)
    (hq : q^(p-1) ≡ 2^(p-1) [MOD p*p]) : forced p q := by
  intro x y z hxy he
  obtain ⟨hy, hz, i, hi, hw, hx⟩ := integral_normalize hc.1 (transferGuard hc hq) hxy he
  have hq' : (q : ℤ)^(p-1) ≡ (↑(2:ℕ):ℤ)^(p-1) [ZMOD ↑(p*p)] := by
    rw [Int.modEq_iff_dvd]
    simpa only [Nat.cast_pow] using hq.dvd
  have hd := hc.2.2.2 i (List.mem_range.mpr hi) (Eq.trans hw hq')
  have hpi : (p : ℤ) ∣ i := Int.natCast_dvd_natCast.mpr hd
  have hpp : (p : ℤ) ∣ ↑(p*p) := Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)
  have hmod := (hx.of_dvd hpp).symm.dvd
  refine ⟨hy, hz, ?_⟩
  simpa only [sub_add_cancel] using dvd_add hmod (dvd_mul_of_dvd_right hpi y)

/-- The exponent is measured in a finite field, without using the candidate
value in the definition of the logarithm. -/
def direct (p : ℕ) (a : Entry) : Prop :=
  p.Prime ∧ a.q.Prime ∧ a.t ^ p % a.q = 2 % a.q ∧
    (∀ u : ℕ, u^p % a.q = 2 % a.q → u % a.q = a.t) ∧
    forced p a.q ∧ (∀ m, fieldLog p a m ↔ m = a.E) ∧ ¬fieldLog p a 0

theorem direct_of_valid {a : Entry} (hs : singleClass p) (hq : a.q.Prime)
    (h : a.q^(p-1) ≡ 2^(p-1) [MOD p*p]) (hc : p.Coprime (a.q-1))
    (hi : indicesOK p) (ha : valid p 2 a) (hne : 0 ≠ a.E) : direct p a := by
  have hf := fieldLog_iff hs.1 hi ha hq
  exact ⟨hs.1, hq, ha.2.2.2.1, fun _ => leftRoot hs.1 hq ha hc,
    forceZero hs h, hf, fun hz => hne ((hf 0).mp hz)⟩

#print axioms fieldPowerInjective
#print axioms leftRoot
#print axioms transferGuard
#print axioms forceZero
#print axioms direct_of_valid
end OddHilbert
