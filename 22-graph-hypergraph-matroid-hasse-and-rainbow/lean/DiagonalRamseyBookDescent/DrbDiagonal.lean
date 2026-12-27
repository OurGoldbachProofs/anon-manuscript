import Mathlib
import DiagonalRamseyBookDescent.DrbExponent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

attribute [local irreducible] drbScale

theorem badCube {g : SmallColor} {S : Finset ℕ} {k l : ℕ} (hg : smallSym g)
    (bad : ¬smallGood g S (k+1) (l+1)) (hl : l ≤ k) (hk : 21000000000 ≤ k) :
    (S.card:ℝ)^3 ≤ ((1+1/100000)*drbRed)^k*drbBlue^l := by
  have hr := zero_lt_one.trans_le (priceOrder.1.trans priceOrder.2)
  have hb := zero_lt_one.trans_le priceOrder.1
  rw [mul_pow]
  exact (noCliqueCube hg bad hl).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (blockGrowth hk) (pow_nonneg hr.le _))
      (pow_nonneg hb.le _))

theorem noCliqueSize {g : SmallColor} {S : Finset ℕ} {k l : ℕ} (hg : smallSym g)
    (bad : ¬smallGood g S (k+1) (l+1)) (hl : l ≤ k) (hk : 21000000000 ≤ k) :
    (S.card:ℝ) ≤ (3539/1000:ℝ)^k := by
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  refine (badCube hg bad hl hk).trans ?_
  have hr := zero_lt_one.trans_le (priceOrder.1.trans priceOrder.2)
  have hn := pow_le_pow_right₀ priceOrder.1 hl
  refine (mul_le_mul_of_nonneg_left hn (by positivity :
    0 ≤ ((1+1/100000)*drbRed)^k)).trans ?_
  rw [← mul_pow,← pow_mul,mul_comm k,pow_mul]
  have hb := zero_lt_one.trans_le priceOrder.1
  exact pow_le_pow_left₀ (by positivity) (by linarith only [cubeCost]) _

theorem ramseyFromBound {U : ℝ} (hu : 0 ≤ U) {k l : ℕ}
    (hb : ∀ g : SmallColor, smallSym g → ∀ S : Finset ℕ, ¬smallGood g S (k+1) (l+1) →
      (S.card:ℝ) ≤ U) : (smallRamsey (k+1) (l+1):ℝ) ≤ U + 1 := by
  have f : smallForces (⌊U⌋₊ + 1) (k+1) (l+1) := by
    intro g hg S hS
    by_contra h
    exact (Nat.not_succ_le_self _) (hS.trans (Nat.le_floor (hb g hg S h)))
  have le : (smallRamsey (k+1) (l+1):ℝ) ≤ ((⌊U⌋₊ + 1:ℕ):ℝ) :=
    by exact_mod_cast (smallRamseyMinimal _ _ _).mp f
  push_cast at le
  exact le.trans (add_le_add (Nat.floor_le hu) le_rfl)

theorem diagonalExplicit (k l : ℕ) (hk : 21000000001 ≤ k) (hl : 0 < l) (hle : l ≤ k) :
    (smallRamsey k l:ℝ) ≤ (3539/1000:ℝ)^k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  have lt : l ≤ k := by omega
  have kt : 21000000000 ≤ k := by omega
  refine (ramseyFromBound (U := (3539/1000:ℝ)^k) (by positivity)
    (fun _ hg _ h => noCliqueSize hg h lt kt)).trans ?_
  rw [pow_succ]
  linarith only [one_le_pow₀ (show (1:ℝ) ≤ 3539/1000 by norm_num) (n := k)]

theorem diagonalEventually :
    ∀ᶠ k : ℕ in Filter.atTop, (smallRamsey k k:ℝ) ≤ (3539/1000:ℝ)^k := by
  filter_upwards [Filter.eventually_ge_atTop 21000000001] with k hk
  exact diagonalExplicit k k hk (by omega) le_rfl

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.badCube
#print axioms DiagonalRamseyBookDescent.noCliqueSize
#print axioms DiagonalRamseyBookDescent.ramseyFromBound
#print axioms DiagonalRamseyBookDescent.diagonalExplicit
#print axioms DiagonalRamseyBookDescent.diagonalEventually
