import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.LinearCombination

namespace TwistCompatibility.Elliptic.Mixed

open Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem lift_square {a b : ℤ_[p]} (h : ‖b^2-a‖ < ‖2*b‖^2) :
    ∃ z : ℚ_[p], z^2 = (a : ℚ_[p]) := by
  let f : Polynomial ℤ_[p] := X^2 - C a
  have he : ‖aeval b f‖ < ‖aeval b f.derivative‖^2 := by
    simpa [f,derivative_pow] using h
  obtain ⟨z,hz,_⟩ := hensels_lemma he
  have hz' : z^2 = a := by simpa [f,sub_eq_zero] using hz
  exact ⟨z,by rw [← PadicInt.coe_pow,hz']⟩

theorem square_mod_eight {n : ℕ} (hn : n % 8 = 1) :
    ∃ z : ℚ_[2], z^2 = (n : ℚ_[2]) := by
  rw [← PadicInt.coe_natCast]
  apply lift_square (b := (1 : ℤ_[2]))
  have hn' : n = 8 * (n/8) + 1 := by omega
  have he : (1 : ℤ_[2])^2 - n = -(2^3) * (n/8 : ℕ) := by
    have t := congrArg (Nat.cast : ℕ → ℤ_[2]) hn'
    push_cast at t
    linear_combination -t
  rw [he,norm_mul,norm_neg,norm_pow,mul_one]
  have h2 : ‖(2:ℤ_[2])‖ = (2:ℝ)⁻¹ := by
    simpa only [Nat.cast_ofNat] using (PadicInt.norm_p (p := 2))
  rw [h2]
  linarith [PadicInt.norm_le_one ((n/8 : ℕ) : ℤ_[2])]

theorem nonsquare_five {n : ℕ} (hn : n % 8 = 5) (z : ℚ_[2]) : z^2 ≠ (n : ℚ_[2]) := by
  intro hz
  have he := PadicInt.norm_le_one (n : ℤ_[2])
  rw [PadicInt.norm_def,PadicInt.coe_natCast,← hz,norm_pow] at he
  let x : ℤ_[2] := ⟨z,show ‖z‖ ≤ 1 by nlinarith [norm_nonneg z]⟩
  have e : x^2 = n := by
    apply Subtype.ext
    exact (PadicInt.coe_pow x 2).trans (hz.trans (PadicInt.coe_natCast _).symm)
  have hv := congrArg (PadicInt.toZModPow 3) e
  rw [map_natCast,map_pow] at hv
  have hu : (n : ZMod (2^3)) = 5 :=
    (ZMod.natCast_eq_natCast_iff n 5 (2^3)).mpr hn
  rw [hu] at hv
  exact (by decide +kernel : ∀ w : ZMod (2^3), w^2 ≠ 5) _ hv

theorem odd_square (hp : p ≠ 2) {a b : ℤ_[p]} (hb : PadicInt.toZMod b ≠ 0)
    (he : PadicInt.toZMod a = (PadicInt.toZMod b)^2) :
    ∃ z : ℚ_[p], z^2 = (a : ℚ_[p]) := by
  apply lift_square (b := b)
  have h2 : ‖(2:ℤ_[p])‖ = 1 := by
    have h : Nat.Coprime p 2 :=
      (Nat.coprime_primes Fact.out Nat.prime_two).mpr hp
    simpa using (PadicInt.norm_natCast_eq_one_iff (p := p) (n := 2)).mpr h
  have hu (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
    rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton,PadicInt.norm_lt_one_iff_dvd]
  have h₁ : ‖b‖ = 1 := le_antisymm (PadicInt.norm_le_one b) (not_lt.mp (mt (hu b).mpr hb))
  rw [norm_mul,h₁,h2,mul_one,one_pow,← hu,map_sub,map_pow,he,sub_self]

end TwistCompatibility.Elliptic.Mixed
