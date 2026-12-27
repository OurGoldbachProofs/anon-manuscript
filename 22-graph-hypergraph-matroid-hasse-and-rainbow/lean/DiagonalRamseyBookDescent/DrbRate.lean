import Mathlib
import DiagonalRamseyBookDescent.DrbDiagonal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

attribute [local irreducible] drbScale

theorem diagonalScale (C : ℝ) (hc : 2 ≤ C) (k : ℕ)
    (hs : drbScale ≤ (C^3/(drbRed*drbBlue))^k) :
    (smallRamsey (k+1) (k+1):ℝ) ≤ C^(k+1) := by
  have p := zero_lt_one.trans_le priceOrder.1
  have q := p.trans_le priceOrder.2
  have c : 1 ≤ C := by linarith
  have pow := one_le_pow₀ c (n := k)
  rw [div_pow,le_div_iff₀] at hs <;> try positivity
  refine (ramseyFromBound (zero_le_one.trans pow) ?_).trans ?_
  · intro g hg S bad
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    refine (noCliqueCube hg bad le_rfl).trans ?_
    rw [mul_pow,← mul_assoc, ← pow_mul, mul_comm 3, pow_mul] at hs
    exact hs
  · rw [pow_succ]
    linarith only [pow, mul_le_mul_of_nonneg_left hc (zero_le_one.trans pow)]

theorem diagonalRate (C : ℝ) (hc : 2 ≤ C) (hp : drbRed*drbBlue < C^3) :
    ∀ᶠ k : ℕ in Filter.atTop, (smallRamsey k k:ℝ) ≤ C^k := by
  have p := zero_lt_one.trans_le priceOrder.1
  have q := p.trans_le priceOrder.2
  have h : 1 < C^3/(drbRed*drbBlue) := (one_lt_div (by positivity)).mpr hp
  obtain ⟨a,ha⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt h).eventually (Filter.eventually_ge_atTop drbScale))
  filter_upwards [Filter.eventually_ge_atTop (a+1)] with k hk
  cases k with
  | zero => omega
  | succ k => exact diagonalScale C hc k (ha k (by omega))

theorem diagonalFine (k : ℕ) (hk : 210000000000001 ≤ k) :
    (smallRamsey k k:ℝ) ≤ (353898301/100000000:ℝ)^k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  apply diagonalScale _ (by norm_num)
  have h : (10:ℝ) ≤ (1+1/1000000000:ℝ)^10000000000 := by
    refine le_trans ?_ (one_add_mul_le_pow (a := (1:ℝ)/1000000000) (by norm_num) 10000000000)
    norm_num
  have b := scaleRatio.trans (pow_le_pow_left₀ (by norm_num) h 21000)
  rw [← pow_mul] at b
  refine b.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1+1/1000000000)
    (show 10000000000*21000 ≤ j by omega)).trans ?_)
  exact pow_le_pow_left₀ (by norm_num) (by norm_num [drbRed,drbBlue]) j

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.diagonalScale
#print axioms DiagonalRamseyBookDescent.diagonalRate
#print axioms DiagonalRamseyBookDescent.diagonalFine
