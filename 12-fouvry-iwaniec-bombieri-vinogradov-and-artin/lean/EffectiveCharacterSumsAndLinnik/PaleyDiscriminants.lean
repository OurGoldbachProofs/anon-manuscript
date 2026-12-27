import EffectiveCharacterSumsAndLinnik.GRHLinnik
import EffectiveCharacterSumsAndLinnik.PaleyLowerBound
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LSeries.PrimesInAP

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveCharacterSumsAndLinnik

def forcingModulus (n : ℕ) := 8 * primorial n

theorem forcing_positive (n : ℕ) : 0 < forcingModulus n :=
  Nat.mul_pos (by decide) (primorial_pos n)

theorem forcing_restrict {n q d : ℕ} (h : (q : ZMod (forcingModulus n)) = -1)
    (hd : d ∣ forcingModulus n) : (q : ZMod d) = -1 := by
  simpa only [map_natCast, map_neg, map_one] using congrArg (ZMod.castHom hd (ZMod d)) h

theorem forcing_mod_eight {n q : ℕ} (h : (q : ZMod (forcingModulus n)) = -1) :
    q % 8 = 7 := by
  have e := forcing_restrict h (show 8 ∣ forcingModulus n from dvd_mul_right _ _)
  exact (ZMod.val_natCast 8 q).symm.trans ((congrArg ZMod.val e).trans (by decide))

theorem forcing_large {n q : ℕ} (hq : q.Prime) (h : (q : ZMod (forcingModulus n)) = -1) :
    n < q := by
  by_contra! he
  have e := forcing_restrict h (dvd_mul_of_dvd_right (hq.dvd_primorial_iff.mpr he) 8)
  let : Fact q.Prime := ⟨hq⟩
  simp at e

theorem forcing_prime {n q p : ℕ} [Fact q.Prime] (h : (q : ZMod (forcingModulus n)) = -1)
    (hp : p.Prime) (hl : p ≤ n) : legendreSym q p = 1 := by
  have hu := forcing_mod_eight h
  have hq : q ≠ 2 := by omega
  by_cases he : p = 2
  · subst p
    rw [Nat.cast_ofNat, legendreSym.at_two hq, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hu, show q%2 ≠ 0 by omega]
  let : Fact p.Prime := ⟨hp⟩
  have e := forcing_restrict h (dvd_mul_of_dvd_right (hp.dvd_primorial_iff.mpr hl) 8)
  have h1 : legendreSym p q = legendreSym p (-1) := by
    unfold legendreSym
    rw [Int.cast_natCast, e, Int.cast_neg, Int.cast_one]
  rw [legendreSym.quadratic_reciprocity' he hq, h1, legendreSym.at_neg_one he,
    ZMod.χ₄_eq_neg_one_pow (hp.mod_two_eq_one_iff_ne_two.mpr he), mul_comm (p/2),
    pow_mul, ZMod.neg_one_pow_div_two_of_three_mod_four (by omega), ← sq,
    pow_right_comm]
  simp

noncomputable def quadCharacter (q : ℕ) [Fact q.Prime] : DirichletCharacter ℂ q :=
  (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)

theorem quad_value {q : ℕ} [Fact q.Prime] (a : ℤ) :
    quadCharacter q a = (legendreSym q a : ℂ) := rfl

theorem forcing_odd {n q : ℕ} [Fact q.Prime] (h : (q : ZMod (forcingModulus n)) = -1) :
    (quadCharacter q).Odd := by
  have hu := forcing_mod_eight h
  have e := quad_value (q := q) (-1)
  rw [legendreSym.at_neg_one (by omega), ZMod.χ₄_nat_three_mod_four (by omega)] at e
  change quadCharacter q (-1) = -1
  simpa using e

theorem forcing_primitive {n q : ℕ} [hq : Fact q.Prime]
    (h : (q : ZMod (forcingModulus n)) = -1) : (quadCharacter q).IsPrimitive := by
  apply ((Nat.dvd_prime hq.out).mp (quadCharacter q).conductor_dvd_level).resolve_left
  intro he
  have ho := forcing_odd h
  rw [(quadCharacter q).eq_one_iff_conductor_eq_one.mpr he] at ho
  exact DirichletCharacter.not_even_and_odd _ ⟨DirichletCharacter.even_one, ho⟩

theorem forcing_values {n q : ℕ} [Fact q.Prime] (h : (q : ZMod (forcingModulus n)) = -1)
    (p : ℕ) (hp : p.Prime) (hl : p ≤ n) : quadCharacter q p = 1 := by
  have e := quad_value (q := q) p
  rw [forcing_prime h hp hl] at e
  simpa using e

theorem long_initial_segment {n q : ℕ} [Fact q.Prime]
    (h : (q : ZMod (forcingModulus n)) = -1) (a : ℕ) (ha : 0 < a) (hb : a ≤ n) :
    legendreSym q a = 1 := by
  have he := small_values n (forcing_values h) a ha hb
  have ht := quad_value (q := q) a
  rw [Int.cast_natCast, he] at ht
  exact_mod_cast ht.symm

theorem unbounded_nonresidue (n : ℕ) :
    ∃ q > n, ∃ hq : Fact q.Prime, ∀ a : ℕ, 0 < a → a ≤ n → @legendreSym q hq a = 1 := by
  let : NeZero (forcingModulus n) := ⟨(forcing_positive n).ne'⟩
  obtain ⟨q,hq,hp,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (show IsUnit (-1 : ZMod (forcingModulus n)) from isUnit_neg_one) n
  let H : Fact q.Prime := ⟨hp⟩
  exact ⟨q,hq,H,long_initial_segment he⟩

theorem forcing_paley {n q : ℕ} [hq : Fact q.Prime]
    (h : (q : ZMod (forcingModulus n)) = -1) {M : ℝ}
    (hm : ∀ i, ‖prefixSum (quadCharacter q) i‖ ≤ M) :
    (Real.log ((n:ℝ)+1)-1)*Real.sqrt q ≤ 2*Real.pi*M :=
  paley_lower hq.out.one_lt (forcing_primitive h) (forcing_odd h) n (forcing_values h) hm

end EffectiveCharacterSumsAndLinnik
