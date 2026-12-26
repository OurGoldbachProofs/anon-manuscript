import PowerReciprocityV3.PowerTools

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace PowerReciprocity

theorem prime128 : Nat.Prime 184683593729 := by
  have hp : 184683593729-1 = 43*2^32 := by decide
  have h : (3:ℕ)^(184683593729-1) ≡ 1 [MOD 184683593729] :=
    (residueStep_correct _ _ (k := 80) (by decide)).trans (by decide +kernel)
  have h₂ : (3:ℕ)^((184683593729-1)/2) ≡ 184683593728 [MOD 184683593729] :=
    (residueStep_correct _ _ (k := 80) (by decide)).trans (by decide +kernel)
  have hq : (3:ℕ)^((184683593729-1)/43) ≡ 55997972434 [MOD 184683593729] :=
    (residueStep_correct _ _ (k := 80) (by decide)).trans (by decide +kernel)
  apply lucas_primality _ ((3:ℕ) : ZMod 184683593729)
  · rw [toField h, Nat.cast_one]
  intro r hr hd
  rw [hp] at hd
  rcases hr.dvd_mul.mp hd with ha | hb
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 43)).mp ha
    rw [he, toField hq]
    decide +kernel
  · have he := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hb)
    rw [he, toField h₂]
    decide +kernel

theorem sign128 : powerSign 184683593729 1 43 64 184683593729 = -1 := by
  apply toPowerSign _ (by decide)
  exact (residueStep_correct _ _ (k := 80) (by decide)).trans (by decide +kernel)

theorem certificate128 : Certificate 184683593729 1 43 64 := by
  have hf : (184683593729*1 : ℕ).primeFactorsList = [184683593729] := by
    rw [mul_one, Nat.primeFactorsList_prime prime128]
  constructor
  · rw [mul_one]
    exact (Nat.prime_iff.mp prime128).squarefree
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
  · rw [hf, List.map_singleton, List.prod_singleton, sign128]

theorem powerSeed128 (r s k : ℕ) {x y z : ℚ} (hx : x ≠ 0) (hz : z ≠ 0) :
    184683593729 * x ^ (128*r) - y ^ (128*s) ≠ 43 * z ^ (64*k) := by
  simpa using allMultipliers certificate128 (by decide) (by exact ⟨32,rfl⟩)
    r s k (y := y) hx hz

theorem oddSeed128 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ z : ZMod p, 184683593729 * (1:ZMod p)^128 - 1^128 = 43 * z^64 := by
  obtain ⟨z,hz⟩ := allTwoPowerOddResidue 6 (by decide) hp
  refine ⟨z, ?_⟩
  change z^64 = 2^(32:ℕ) at hz
  rw [hz]
  norm_num

#print axioms prime128
#print axioms sign128
#print axioms certificate128
#print axioms powerSeed128
#print axioms oddSeed128
end PowerReciprocity
