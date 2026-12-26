import PowerReciprocityV3.OddSymbols
import PowerReciprocityV3.PowerTools

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 110000
set_option maxHeartbeats 49000000
set_option exponentiation.threshold 4096

namespace TwoPrimeObstructions
open OddHilbert PowerReciprocity

def row59 : Entry := ⟨30366462199,25793097039,2,27,0⟩
def row61 : Entry := ⟨648818081,161239611,2,7,0⟩

theorem sign59 : valid 59 2 row59 := by decide +kernel

theorem sign61 : valid 61 2 row61 := by decide +kernel

theorem chart59 : singleClass 59 := by decide +kernel

theorem chart61 : singleClass 61 := by decide +kernel

theorem prime59 : row59.q.Prime := by
  have hf : row59.q-1 = 2 * 3 * 48481 * 104393 := by decide
  apply lucas_primality _ ((6:ℕ) : ZMod row59.q)
  · rw [toField (residueStep_correct _ _ (k := 36) (by decide))]
    decide +kernel
  intro l hl hd
  rw [hf] at hd
  rcases hl.dvd_mul.mp hd with hd | hh
  swap
  · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num : Nat.Prime 104393)).mp hh,
      toField (residueStep_correct _ _ (k := 36) (by decide))]
    decide +kernel
  rcases hl.dvd_mul.mp hd with hd | hh
  swap
  · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num : Nat.Prime 48481)).mp hh,
      toField (residueStep_correct _ _ (k := 36) (by decide))]
    decide +kernel
  rcases hl.dvd_mul.mp hd with hd | hh
  swap
  · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num : Nat.Prime 3)).mp hh,
      toField (residueStep_correct _ _ (k := 36) (by decide))]
    decide +kernel
  have hh := hd
  · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num : Nat.Prime 2)).mp hh,
      toField (residueStep_correct _ _ (k := 36) (by decide))]
    decide +kernel

#print axioms prime59

theorem prime61 : row61.q.Prime := by
  have hf : row61.q-1 = 2^5 * 5 * 19^2 * 47 * 239 := by decide
  apply lucas_primality _ ((13:ℕ) : ZMod row61.q)
  · rw [toField (residueStep_correct _ _ (k := 36) (by decide))]
    decide +kernel
  intro l hl hd
  rw [hf] at hd
  rcases hl.dvd_mul.mp hd with hd | hh
  swap
  · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num : Nat.Prime 239)).mp hh,
      toField (residueStep_correct _ _ (k := 36) (by decide))]
    decide +kernel
  rcases hl.dvd_mul.mp hd with hd | hh
  swap
  · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num : Nat.Prime 47)).mp hh,
      toField (residueStep_correct _ _ (k := 36) (by decide))]
    decide +kernel
  rcases hl.dvd_mul.mp hd with hd | hh
  swap
  · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num : Nat.Prime 19)).mp (hl.dvd_of_dvd_pow hh),
      toField (residueStep_correct _ _ (k := 36) (by decide))]
    decide +kernel
  rcases hl.dvd_mul.mp hd with hd | hh
  swap
  · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num : Nat.Prime 5)).mp hh,
      toField (residueStep_correct _ _ (k := 36) (by decide))]
    decide +kernel
  have hh := hd
  · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num : Nat.Prime 2)).mp (hl.dvd_of_dvd_pow hh),
      toField (residueStep_correct _ _ (k := 36) (by decide))]
    decide +kernel

#print axioms prime61

theorem obstruction59 : direct 59 row59 := by
  refine direct_of_valid chart59 prime59 ?_ ?_ ?_ sign59 ?_
  all_goals decide +kernel

theorem obstruction61 : direct 61 row61 := by
  refine direct_of_valid chart61 prime61 ?_ ?_ ?_ sign61 ?_
  all_goals decide +kernel

#print axioms sign59
#print axioms sign61
#print axioms chart59
#print axioms chart61
#print axioms obstruction59
#print axioms obstruction61
end TwoPrimeObstructions
