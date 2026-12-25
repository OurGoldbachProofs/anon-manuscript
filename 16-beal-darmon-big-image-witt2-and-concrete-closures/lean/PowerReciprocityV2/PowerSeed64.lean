import PowerReciprocityV2.QuarticDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace PowerReciprocity

theorem residueStep {a r m : ℤ} {i : ℕ} (j : ℕ) (h : a ^ i ≡ r [ZMOD m]) :
    a ^ (i*j) % m = r ^ j % m := by
  rw [pow_mul]
  exact h.pow j

theorem seedSign : powerSign 3604481 1 55 32 3604481 = -1 := by
  have h : (((3604481:ℤ)-↑(1:ℕ))*(↑(55:ℕ):ℤ)^(32-1:ℕ))^55 ≡ 93351 [ZMOD 3604481] := by decide +kernel
  unfold powerSign
  rw [show (3604481-1 : ℕ) / (2*32) = 55*1024 by decide]
  rw [show (↑(3604481:ℕ):ℤ) = 3604481 by rfl, residueStep 1024 h]
  decide +kernel

theorem sixtyFourthCertificate : Certificate 3604481 1 55 32 := by
  have hf : (3604481*1 : ℕ).primeFactorsList = [3604481] := by decide +kernel
  constructor
  · rw [Nat.squarefree_iff_minSqFac]
    decide +kernel
  · rw [Nat.squarefree_iff_minSqFac]
    decide +kernel
  · decide +kernel
  · rw [hf]
    simp only [List.mem_singleton]
    rintro p rfl
    decide +kernel
  · rw [hf]
    simp only [List.mem_singleton]
    rintro p rfl
    decide +kernel
  · rw [hf, List.map_singleton, List.prod_singleton, seedSign]

theorem lowerLevel : powerSign 3604481 1 55 16 3604481 = 1 ∧
    ((3604480 : ℤ) * 55^31)^56320 % 3604481 = 3604480 := by
  constructor
  · have h : (((3604481:ℤ)-↑(1:ℕ))*(↑(55:ℕ):ℤ)^(16-1:ℕ))^55 ≡ 3026222 [ZMOD 3604481] := by decide +kernel
    unfold powerSign
    rw [show (3604481-1 : ℕ) / (2*16) = 55*2048 by decide]
    rw [show (↑(3604481:ℕ):ℤ) = 3604481 by rfl, residueStep 2048 h]
    decide +kernel
  · have h : ((3604480:ℤ)*55^31)^55 ≡ 93351 [ZMOD 3604481] := by decide +kernel
    rw [show 56320 = 55 * 1024 by decide, residueStep 1024 h]
    decide +kernel

theorem sixtyFourthSeed (r s k : ℕ) {x y z : ℚ} (hx : x ≠ 0) (hz : z ≠ 0) :
    3604481 * x ^ (64*r) - y ^ (64*s) ≠ 55 * z ^ (32*k) := by
  simpa using allMultipliers sixtyFourthCertificate (by decide) (by exact ⟨16,rfl⟩)
    r s k (y := y) hx hz

/-- For odd residue primes one can always take X=Y=1.
Use a square root of ±2 or a Fermat power in the last residue class. -/
theorem oddResidue {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ z : ZMod p, z ^ 32 = 65536 := by
  have hh := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : Nat.Prime p)).mpr hp
  by_cases h : p % 8 = 1 ∨ p % 8 = 7
  · obtain ⟨x,hx⟩ := squareTwo hp h
    refine ⟨x, ?_⟩
    rw [show 32 = 2*16 from rfl, pow_mul, sq, ← hx]
    norm_num
  · by_cases h3 : p % 8 = 3
    · obtain ⟨x,hx⟩ := squareMinusTwo hp h3
      refine ⟨x, ?_⟩
      rw [show 32 = 2*16 from rfl, pow_mul, sq, ← hx]
      norm_num
    have h5 : p % 8 = 5 := by omega
    have hu : (2 : ZMod p) ≠ 0 := by
      have hl : 2 < p := by omega
      rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hl
    have hm := ZMod.pow_card_sub_one_eq_one hu
    refine ⟨(2 : ZMod p) ^ (p / 8 + 1), ?_⟩
    rw [← pow_mul, show (p / 8 + 1) * 32 = (p-1)*4 + 16 by omega,
      pow_add, pow_mul, hm]
    norm_num

theorem oddSeed {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ z : ZMod p, 3604481 * (1:ZMod p)^64 - 1^64 = 55 * z^32 := by
  obtain ⟨z,hz⟩ := oddResidue hp
  exact ⟨z, by rw [hz]; norm_num⟩

#print axioms residueStep
#print axioms seedSign
#print axioms sixtyFourthCertificate
#print axioms lowerLevel
#print axioms sixtyFourthSeed
#print axioms oddResidue
#print axioms oddSeed

end PowerReciprocity
