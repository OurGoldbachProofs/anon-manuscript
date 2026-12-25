import QuarticDescent
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace PowerReciprocity

theorem thirtySecondCertificate : Certificate 769 1 3 16 := by
  have hf : (769*1 : ℕ).primeFactorsList = [769] := by decide +kernel
  constructor
  · rw [Nat.squarefree_iff_minSqFac]
    decide +kernel
  · rw [Nat.squarefree_iff_minSqFac]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [hf]
    simp only [List.mem_singleton]
    rintro p rfl
    decide +kernel
  · rw [hf]
    decide +kernel

theorem lowerLevel : powerSign 769 1 3 8 769 = 1 ∧
    ((768 : ℕ) * 3^15)^24 % 769 = 768 := by
  decide +kernel

theorem thirtySecondSeed (r s k : ℕ) {x y z : ℚ} (hx : x ≠ 0) (hz : z ≠ 0) :
    769 * x ^ (32*r) - y ^ (32*s) ≠ 3 * z ^ (16*k) := by
  simpa using allMultipliers thirtySecondCertificate (by decide) (by exact ⟨8,rfl⟩)
    r s k (y := y) hx hz

/-- For odd residue primes one can always take X=Y=1.
Use a square root of ±2 or a Fermat power in the last residue class. -/
theorem oddResidue {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ z : ZMod p, z ^ 16 = 256 := by
  have hh := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : Nat.Prime p)).mpr hp
  by_cases h : p % 8 = 1 ∨ p % 8 = 7
  · obtain ⟨x,hx⟩ := (ZMod.exists_sq_eq_two_iff hp).mpr h
    refine ⟨x, ?_⟩
    rw [show 16 = 2*8 from rfl, pow_mul, sq, ← hx]
    norm_num
  · by_cases h3 : p % 8 = 3
    · obtain ⟨x,hx⟩ := (ZMod.exists_sq_eq_neg_two_iff hp).mpr (.inr h3)
      refine ⟨x, ?_⟩
      rw [show 16 = 2*8 from rfl, pow_mul, sq, ← hx]
      norm_num
    have h5 : p % 8 = 5 := by omega
    have hu : (2 : ZMod p) ≠ 0 := by
      have hl : 2 < p := by omega
      rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hl
    have hm := ZMod.pow_card_sub_one_eq_one hu
    refine ⟨(2 : ZMod p) ^ (p / 8 + 1), ?_⟩
    rw [← pow_mul, show (p / 8 + 1) * 16 = (p-1)*2 + 8 by omega,
      pow_add, pow_mul, hm]
    norm_num

theorem oddSeed {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ z : ZMod p, 769 * (1:ZMod p)^32 - 1^32 = 3 * z^16 := by
  obtain ⟨z,hz⟩ := oddResidue hp
  exact ⟨z, by rw [hz]; norm_num⟩

#print axioms thirtySecondCertificate
#print axioms lowerLevel
#print axioms thirtySecondSeed
#print axioms oddResidue
#print axioms oddSeed

end PowerReciprocity
