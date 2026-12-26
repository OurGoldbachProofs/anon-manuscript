import PowerReciprocityV3.PowerTools

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace PowerReciprocity

theorem prime256 : Nat.Prime 2619437658466756329473 := by
  have hp : 2619437658466756329473-1 = 71*2^65 := by decide
  have h : (3:ℕ)^(2619437658466756329473-1) ≡ 1 [MOD 2619437658466756329473] :=
    (residueStep_correct _ _ (k := 80) (by decide)).trans (by decide +kernel)
  have h₂ : (3:ℕ)^((2619437658466756329473-1)/2) ≡ 2619437658466756329472 [MOD 2619437658466756329473] :=
    (residueStep_correct _ _ (k := 80) (by decide)).trans (by decide +kernel)
  have hq : (3:ℕ)^((2619437658466756329473-1)/71) ≡ 2279258647191698859037 [MOD 2619437658466756329473] :=
    (residueStep_correct _ _ (k := 80) (by decide)).trans (by decide +kernel)
  apply lucas_primality _ ((3:ℕ) : ZMod 2619437658466756329473)
  · rw [toField h, Nat.cast_one]
  intro r hr hd
  rw [hp] at hd
  rcases hr.dvd_mul.mp hd with ha | hb
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 71)).mp ha
    rw [he, toField hq]
    decide +kernel
  · have he := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hb)
    rw [he, toField h₂]
    decide +kernel

theorem sign256 : powerSign 2619437658466756329473 1 142 128 2619437658466756329473 = -1 := by
  apply toPowerSign _ (by decide)
  exact (residueStep_correct _ _ (k := 80) (by decide)).trans (by decide +kernel)

theorem certificate256 : Certificate 2619437658466756329473 1 142 128 := by
  have hf : (2619437658466756329473*1 : ℕ).primeFactorsList = [2619437658466756329473] := by
    rw [mul_one, Nat.primeFactorsList_prime prime256]
  constructor
  · rw [mul_one]
    exact (Nat.prime_iff.mp prime256).squarefree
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
  · rw [hf, List.map_singleton, List.prod_singleton, sign256]

theorem powerSeed256 (r s k : ℕ) {x y z : ℚ} (hx : x ≠ 0) (hz : z ≠ 0) :
    2619437658466756329473 * x ^ (256*r) - y ^ (256*s) ≠ 142 * z ^ (128*k) := by
  simpa using allMultipliers certificate256 (by decide) (by exact ⟨64,rfl⟩)
    r s k (y := y) hx hz

theorem oddSeed256 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ z : ZMod p, 2619437658466756329473 * (1:ZMod p)^256 - 1^256 = 142 * z^128 := by
  obtain ⟨z,hz⟩ := allTwoPowerOddResidue 7 (by decide) hp
  refine ⟨z, ?_⟩
  change z^128 = 2^(64:ℕ) at hz
  rw [hz]
  norm_num

#print axioms prime256
#print axioms sign256
#print axioms certificate256
#print axioms powerSeed256
#print axioms oddSeed256
end PowerReciprocity
