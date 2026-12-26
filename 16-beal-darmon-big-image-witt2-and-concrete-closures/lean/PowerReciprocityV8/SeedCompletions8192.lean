import PowerReciprocityV8.PowerSeed8192
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 8192
namespace DyadicAltitude8192
open Polynomial

theorem liftPower {d : ℕ} {p : ℕ} [Fact p.Prime] {b : ℤ}
    (h : ‖((1-b:ℤ) : ℤ_[p])‖ < ‖((d:ℕ) : ℤ_[p])‖^2) :
    ∃ u : ℤ_[p], u ≠ 0 ∧ u^d = b := by
  let F : Polynomial ℤ := X^d - C b
  have hF (x : ℤ_[p]) : aeval x F = x^d - b := by simp [F]
  have hd : aeval (1 : ℤ_[p]) (derivative F) = ((d:ℕ) : ℤ_[p]) := by
    simp [F, derivative_X_pow]
  have hl : ‖aeval (1 : ℤ_[p]) F‖ < ‖aeval (1 : ℤ_[p]) (derivative F)‖ ^ 2 := by
    rw [hF, hd, one_pow]
    simpa only [Int.cast_sub, Int.cast_one] using h
  obtain ⟨u, hu, hv, _⟩ := hensels_lemma hl
  rw [hF] at hu
  refine ⟨u, ?_, sub_eq_zero.mp hu⟩
  intro he
  rw [he, zero_sub, norm_neg, norm_one] at hv
  exact (not_lt_of_ge (PadicInt.norm_le_one _)) hv

theorem oddInput {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ z : ℕ, z ≠ 0 ∧
      ‖((1 - ((P:ℤ) - 39103*(z:ℤ)^4096):ℤ) : ℤ_[p])‖ < ‖((8192:ℕ) : ℤ_[p])‖^2 := by
  obtain ⟨x,hx,he⟩ := oddReduction hp
  refine ⟨x.val, fun hv => hx (by simpa only [hv, Nat.cast_zero] using
    (ZMod.natCast_zmod_val x).symm), ?_⟩
  have hc : p.Coprime 8192 := by
    rw [show 8192 = 2^13 by decide]
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out |>.mpr
      (fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h))).pow_right _
  rw [PadicInt.norm_natCast_eq_one_iff.mpr hc, one_pow, PadicInt.norm_int_lt_one_iff_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, ← he]
  ring

theorem dyadicInput :
    ‖((1 - ((P:ℤ) - 39103*2^4096):ℤ) : ℤ_[2])‖ < ‖((8192:ℕ) : ℤ_[2])‖^2 := by
  have hb := (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (n := 27)).mpr
    (show (↑(2:ℕ):ℤ)^27 ∣ 1 - ((P:ℤ) - 39103*2^4096) from strongLiftInput.1.dvd)
  apply lt_of_le_of_lt hb
  rw [show 8192 = (2:ℕ)^13 by decide, Nat.cast_pow, PadicInt.norm_p_pow]
  norm_num

theorem allFinite (p : ℕ) [Fact p.Prime] :
    ∃ y z : ℚ_[p], y ≠ 0 ∧ z ≠ 0 ∧ (P : ℚ_[p]) - y^8192 = 39103*z^4096 := by
  have step : ∃ z : ℕ, z ≠ 0 ∧
      ‖((1 - ((P:ℤ) - 39103*(z:ℤ)^4096):ℤ) : ℤ_[p])‖ < ‖((8192:ℕ) : ℤ_[p])‖^2 := by
    by_cases hp : p = 2
    · subst p
      exact ⟨2, by decide, dyadicInput⟩
    exact oddInput hp
  obtain ⟨z,hz,hi⟩ := step
  obtain ⟨y,hy,he⟩ := liftPower hi
  refine ⟨y,z,PadicInt.coe_ne_zero.mpr hy,Nat.cast_ne_zero.mpr hz,?_⟩
  rw [← PadicInt.coe_pow, he, PadicInt.coe_intCast]
  push_cast
  ring

theorem atInfinity : ∃ y : ℝ, 0 < y ∧ (P : ℝ) - y^8192 = 39103 := by
  have hp : 0 < (P : ℝ) - 39103 := sub_pos.mpr (by exact_mod_cast (show 39103 < P by decide))
  refine ⟨((P : ℝ) - 39103) ^ (((8192:ℕ) : ℝ)⁻¹), Real.rpow_pos_of_pos hp _, ?_⟩
  rw [Real.rpow_inv_natCast_pow hp.le (by decide)]
  ring


def positivePowers (F : Type*) [Field F] (r s k : ℕ) : Prop :=
  ∃ x y z : F, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
    P*x^(8192*r) - y^(8192*s) = 39103*z^(4096*k)

/-- Weighted rescaling in each completion together with the rational obstruction. -/
theorem everywhereLocal (r s k : ℕ) (hr : 0 < r) (hs : 0 < s) (hk : Odd k)
    (hrs : r.Coprime s) (hrk : r.Coprime k) (hsk : s.Coprime k) :
    ¬positivePowers ℚ r s k ∧ positivePowers ℝ r s k ∧
    ∀ (p : ℕ) [Fact p.Prime], positivePowers ℚ_[p] r s k := by
  constructor
  · rintro ⟨x,y,z,hx,_,hz,he⟩
    exact rationalExclusion r s k hx hz he
  unfold positivePowers
  constructor
  · obtain ⟨y,hy,he⟩ := atInfinity
    simpa only [one_mul] using PowerReciprocity.localAdjustment (n := 4096)
      (A := (P : ℝ)) (B := 1) (C := 39103) hr hs hk hrs hrk hsk
      one_ne_zero hy.ne' one_ne_zero (by simpa only [one_pow, mul_one, one_mul] using he)
  · intro p hp
    obtain ⟨y,z,hy,hz,he⟩ := allFinite p
    simpa only [one_mul] using PowerReciprocity.localAdjustment (n := 4096)
      (A := (P : ℚ_[p])) (B := 1) (C := 39103) hr hs hk hrs hrk hsk
      one_ne_zero hy hz (by simpa only [one_pow, mul_one, one_mul] using he)

#print axioms everywhereLocal
#print axioms liftPower
#print axioms oddInput
#print axioms dyadicInput
#print axioms allFinite
#print axioms atInfinity
end DyadicAltitude8192
