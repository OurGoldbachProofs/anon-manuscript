import PowerReciprocityV3.PowerTools

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option exponentiation.threshold 2048
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

namespace DyadicAltitude
open PowerReciprocity

abbrev P : ℕ := 2708377201848404614113953049637580917750831895759663462300159411631796334074856489313978608229714492393386435353670182272458284328013207129179597099228987393

theorem lucasThree : Nat.Prime P := by
  have eq : P-1 = 101 * 2^513 := by decide
  have h : (3:ℕ)^(P-1) ≡ 1 [MOD P] :=
    (residueStep_correct _ _ (k := 521) (by decide)).trans (by decide +kernel)
  have h₂ : (3:ℕ)^((P-1)/2) ≡ P-1 [MOD P] :=
    (residueStep_correct _ _ (k := 521) (by decide)).trans (by decide +kernel)
  have h₁₀₁ : (3:ℕ)^((P-1)/101) ≡ 386553866505639568901988258769568280642596186877525903378679273971122794982141081357768198377183742620265608457488252304023392502157755741407912732920763788 [MOD P] :=
    (residueStep_correct _ _ (k := 521) (by decide)).trans (by decide +kernel)
  apply lucas_primality _ ((3:ℕ) : ZMod P)
  · rw [toField h, Nat.cast_one]
  intro r hr hd
  rw [eq] at hd
  rcases hr.dvd_mul.mp hd with ha | hb
  · rw [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 101)).mp ha, toField h₁₀₁]
    decide +kernel
  · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hb), toField h₂]
    decide +kernel

theorem topCharacter :
    ((P-1)*202^(1024-1))^((P-1)/(2*1024)) ≡ P-1 [MOD P] :=
  (residueStep_correct _ _ (k := 521) (by decide)).trans (by decide +kernel)

theorem previousCharacter :
    ((P-1)*202^511)^((P-1)/1024) ≡ 1 [MOD P] :=
  (residueStep_correct _ _ (k := 521) (by decide)).trans (by decide +kernel)

theorem descentData : Certificate P 1 202 1024 := by
  have hf : (P*1).primeFactorsList = [P] := by
    rw [mul_one, Nat.primeFactorsList_prime lucasThree]
  constructor
  · rw [mul_one]
    exact (Nat.prime_iff.mp lucasThree).squarefree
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
    P * x ^ (2048*r) - y ^ (2048*s) ≠ 202 * z ^ (1024*k) := by
  simpa using allMultipliers descentData (by decide) (by exact ⟨512,rfl⟩)
    r s k (y := y) hx hz

theorem oddReduction {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ z : ZMod p, z ≠ 0 ∧ (P : ZMod p) - 1 = 202 * z^1024 := by
  obtain ⟨z,hz⟩ := allTwoPowerOddResidue 10 (by decide) hp
  change z^1024 = 2^(512:ℕ) at hz
  refine ⟨z, ?_, ?_⟩
  · have h₂ : (2 : ZMod p) ≠ 0 := by
      rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
    intro h
    rw [h,zero_pow (by decide : 1024 ≠ 0)] at hz
    exact pow_ne_zero _ h₂ hz.symm
  · rw [hz, show P = 202*2^512+1 by decide]
    push_cast
    ring

theorem strongLiftInput : (P : ℤ) - 202*2^1024 ≡ 1 [ZMOD (2:ℤ)^23] ∧
    (1023:ℕ)^2 = 1046529 ∧ 4*1046529^2 = (4380891791364:ℕ) := by decide +kernel

#print axioms lucasThree
#print axioms topCharacter
#print axioms previousCharacter
#print axioms descentData
#print axioms rationalExclusion
#print axioms oddReduction
#print axioms strongLiftInput
end DyadicAltitude
