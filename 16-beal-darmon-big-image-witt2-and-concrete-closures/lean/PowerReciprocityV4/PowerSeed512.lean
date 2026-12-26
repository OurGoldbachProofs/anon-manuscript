import PowerReciprocityV3.PowerTools

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

namespace DyadicObstruction
open PowerReciprocity

abbrev P : ℕ := 7145929705339707732730866756067132440577

theorem lucasFive : Nat.Prime P := by
  have eq : P-1 = 3 * 7 * 2^128 := by decide
  have h : (5:ℕ)^(P-1) ≡ 1 [MOD P] :=
    (residueStep_correct _ _ (k := 134) (by decide)).trans (by decide +kernel)
  have h₂ : (5:ℕ)^((P-1)/2) ≡ P-1 [MOD P] :=
    (residueStep_correct _ _ (k := 134) (by decide)).trans (by decide +kernel)
  have h₃ : (5:ℕ)^((P-1)/3) ≡ 6926644114561205365636538732032677850943 [MOD P] :=
    (residueStep_correct _ _ (k := 134) (by decide)).trans (by decide +kernel)
  have h₇ : (5:ℕ)^((P-1)/7) ≡ 819384134099699443468573954699378903498 [MOD P] :=
    (residueStep_correct _ _ (k := 134) (by decide)).trans (by decide +kernel)
  apply lucas_primality _ ((5:ℕ) : ZMod P)
  · rw [toField h, Nat.cast_one]
  intro r hr hd
  rw [eq] at hd
  rcases hr.dvd_mul.mp hd with ha | hb
  · rcases hr.dvd_mul.mp ha with hc | hd'
    · rw [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 3)).mp hc, toField h₃]
      decide +kernel
    · rw [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 7)).mp hd', toField h₇]
      decide +kernel
  · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hb), toField h₂]
    decide +kernel

theorem topCharacter :
    ((P-1)*21^(256-1))^((P-1)/(2*256)) ≡ P-1 [MOD P] :=
  (residueStep_correct _ _ (k := 134) (by decide)).trans (by decide +kernel)

theorem previousCharacter :
    ((P-1)*21^127)^((P-1)/256) ≡ 1 [MOD P] :=
  (residueStep_correct _ _ (k := 134) (by decide)).trans (by decide +kernel)

theorem descentData : Certificate P 1 21 256 := by
  have hf : (P*1).primeFactorsList = [P] := by
    rw [mul_one, Nat.primeFactorsList_prime lucasFive]
  constructor
  · rw [mul_one]
    exact (Nat.prime_iff.mp lucasFive).squarefree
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
  · rw [hf, List.map_singleton, List.prod_singleton]
    apply toPowerSign _ (by decide)
    exact topCharacter

theorem rationalExclusion (r s k : ℕ) {x y z : ℚ} (hx : x ≠ 0) (hz : z ≠ 0) :
    P * x ^ (512*r) - y ^ (512*s) ≠ 21 * z ^ (256*k) := by
  simpa using allMultipliers descentData (by decide) (by exact ⟨128,rfl⟩)
    r s k (y := y) hx hz

theorem oddReduction {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ z : ZMod p, z ≠ 0 ∧ (P : ZMod p) - 1 = 21 * z^256 := by
  obtain ⟨z,hz⟩ := allTwoPowerOddResidue 8 (by decide) hp
  change z^256 = 2^(128:ℕ) at hz
  refine ⟨z, ?_, ?_⟩
  · have h₂ : (2 : ZMod p) ≠ 0 := by
      rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
    intro h
    rw [h,zero_pow (by decide : 256 ≠ 0)] at hz
    exact pow_ne_zero _ h₂ hz.symm
  · rw [hz, show P = 21*2^128+1 by decide]
    push_cast
    ring

theorem strongLiftInput : (P : ℤ) - 21*2^256 ≡ 1 [ZMOD (2:ℤ)^19] ∧
    (255:ℕ)^2 = 65025 ∧ 4*65025^2 = (16913002500:ℕ) := by decide +kernel

#print axioms lucasFive
#print axioms topCharacter
#print axioms previousCharacter
#print axioms descentData
#print axioms rationalExclusion
#print axioms oddReduction
#print axioms strongLiftInput
end DyadicObstruction
