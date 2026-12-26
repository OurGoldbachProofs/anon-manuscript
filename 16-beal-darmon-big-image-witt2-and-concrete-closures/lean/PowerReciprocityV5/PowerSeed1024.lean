import PowerReciprocityV3.PowerTools

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option exponentiation.threshold 1024
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

namespace LargePowerDescent
open PowerReciprocity

abbrev P : ℕ := 11810793102206251933204240470886166601033538435895337532024673568807139223273473

theorem lucasEleven : Nat.Prime P := by
  have eq : P-1 = 3 * 17 * 2^257 := by decide
  have h : (11:ℕ)^(P-1) ≡ 1 [MOD P] :=
    (residueStep_correct _ _ (k := 264) (by decide)).trans (by decide +kernel)
  have h₂ : (11:ℕ)^((P-1)/2) ≡ P-1 [MOD P] :=
    (residueStep_correct _ _ (k := 264) (by decide)).trans (by decide +kernel)
  have h₃ : (11:ℕ)^((P-1)/3) ≡ 5596400950031076148310736082213496090831048820148715336023385378597770934446307 [MOD P] :=
    (residueStep_correct _ _ (k := 264) (by decide)).trans (by decide +kernel)
  have h₁₇ : (11:ℕ)^((P-1)/17) ≡ 8514714773145976709270014934174954652374164740633634431286040153537472339875572 [MOD P] :=
    (residueStep_correct _ _ (k := 264) (by decide)).trans (by decide +kernel)
  apply lucas_primality _ ((11:ℕ) : ZMod P)
  · rw [toField h, Nat.cast_one]
  intro r hr hd
  rw [eq] at hd
  rcases hr.dvd_mul.mp hd with ha | hb
  · rcases hr.dvd_mul.mp ha with hc | hd'
    · rw [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 3)).mp hc, toField h₃]
      decide +kernel
    · rw [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 17)).mp hd', toField h₁₇]
      decide +kernel
  · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hb), toField h₂]
    decide +kernel

theorem topCharacter :
    ((P-1)*102^(512-1))^((P-1)/(2*512)) ≡ P-1 [MOD P] :=
  (residueStep_correct _ _ (k := 264) (by decide)).trans (by decide +kernel)

theorem previousCharacter :
    ((P-1)*102^255)^((P-1)/512) ≡ 1 [MOD P] :=
  (residueStep_correct _ _ (k := 264) (by decide)).trans (by decide +kernel)

theorem descentData : Certificate P 1 102 512 := by
  have hf : (P*1).primeFactorsList = [P] := by
    rw [mul_one, Nat.primeFactorsList_prime lucasEleven]
  constructor
  · rw [mul_one]
    exact (Nat.prime_iff.mp lucasEleven).squarefree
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
    P * x ^ (1024*r) - y ^ (1024*s) ≠ 102 * z ^ (512*k) := by
  simpa using allMultipliers descentData (by decide) (by exact ⟨256,rfl⟩)
    r s k (y := y) hx hz

theorem oddReduction {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ z : ZMod p, z ≠ 0 ∧ (P : ZMod p) - 1 = 102 * z^512 := by
  obtain ⟨z,hz⟩ := allTwoPowerOddResidue 9 (by decide) hp
  change z^512 = 2^(256:ℕ) at hz
  refine ⟨z, ?_, ?_⟩
  · have h₂ : (2 : ZMod p) ≠ 0 := by
      rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
    intro h
    rw [h,zero_pow (by decide : 512 ≠ 0)] at hz
    exact pow_ne_zero _ h₂ hz.symm
  · rw [hz, show P = 102*2^256+1 by decide]
    push_cast
    ring

theorem strongLiftInput : (P : ℤ) - 102*2^512 ≡ 1 [ZMOD (2:ℤ)^21] ∧
    (511:ℕ)^2 = 261121 ∧ 4*261121^2 = (272736706564:ℕ) := by decide +kernel

#print axioms lucasEleven
#print axioms topCharacter
#print axioms previousCharacter
#print axioms descentData
#print axioms rationalExclusion
#print axioms oddReduction
#print axioms strongLiftInput
end LargePowerDescent
