import Mathlib
import DiagonalRamseyBookDescent.DrbAlternate
import DiagonalRamseyBookDescent.DrbRate
import DiagonalRamseyBookDescent.DrbWallis
import DiagonalRamseyBookDescent.DrbBoost
import DiagonalRamseyBookDescent.DrbBatch
import DiagonalRamseyBookDescent.DrbCertified
import DiagonalRamseyBookDescent.DrbRatios
import DiagonalRamseyBookDescent.DrbObstructions
import DiagonalRamseyBookDescent.DrbIncidence
import DiagonalRamseyBookDescent.DrbSmallExoo
import DiagonalRamseyBookDescent.DrbSmallCyclic
import DiagonalRamseyBookDescent.DrbWallCover
import DiagonalRamseyBookDescent.DrbWallDerivation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

theorem diagonalRamsey (k : ℕ) (hk : 21000000001 ≤ k) :
    (smallRamsey k k : ℝ) ≤ (3539/1000:ℝ)^k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact certifiedDiagonal j (by omega)

theorem ramseyWitnesses :
    smallRamsey 3 3 = 6 ∧ smallRamsey 3 4 = 9 ∧ smallRamsey 3 5 = 14 ∧
    smallRamsey 4 4 = 18 ∧ 43 ≤ smallRamsey 5 5 :=
  ⟨smallRamsey33, smallRamsey34, smallRamsey35, smallRamsey44, smallRamsey55⟩

theorem strictThreshold :
    (3539/1000:ℝ) < Real.exp (1305/1000) ∧ (3539/1000:ℝ) < 369507/100000 := by
  constructor
  · have a := Real.add_one_le_exp (1305/1000/32)
    have b := pow_le_pow_left₀ (by norm_num) a 32
    rw [← Real.exp_nat_mul,show (↑(32:ℕ):ℝ)*(1305/1000/32) = 1305/1000 by norm_num] at b
    exact lt_of_lt_of_le (by norm_num) b
  · norm_num

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.diagonalRamsey
#print axioms DiagonalRamseyBookDescent.ramseyWitnesses
#print axioms DiagonalRamseyBookDescent.strictThreshold
