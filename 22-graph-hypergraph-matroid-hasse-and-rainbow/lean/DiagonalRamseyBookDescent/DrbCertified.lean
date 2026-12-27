import Mathlib
import DiagonalRamseyBookDescent.DrbCalculus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

set_option exponentiation.threshold 22000
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem marginScale : 100000*pageFactor^2*(40000:ℝ)^2051 ≤ 10^21000 := by
  norm_num [pageFactor]

attribute [local irreducible] pageFactor

theorem treeMargin (k : ℕ) (hk : 21000000000 ≤ k) :
    100000*pageFactor^2*drbRed^k*drbBlue^k <
      (1/40000:ℝ)^2050 * ((3539/1000:ℝ)^k/40000) * ((3539/1000:ℝ)^k)^2 := by
  have e : (10:ℝ) ≤ (1+1/100000:ℝ)^1000000 := by
    refine le_trans ?_ (one_add_mul_le_pow (a := (1:ℝ)/100000) (by norm_num) 1000000)
    norm_num
  have b := marginScale.trans (pow_le_pow_left₀ (by norm_num) e 21000)
  rw [← pow_mul] at b
  have c := b.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1+1/100000) hk)
  have pos := zero_lt_one.trans_le priceOrder.1
  have pos' := pos.trans_le priceOrder.2
  have m := mul_le_mul_of_nonneg_left c (pow_nonneg (mul_pos pos' pos).le k)
  have u := pow_lt_pow_left₀ cubeCost (by positivity) (by omega : k ≠ 0)
  rw [mul_pow (drbRed*drbBlue)] at u
  have r := lt_of_le_of_lt m u
  rw [mul_pow, ← pow_mul (3539/1000:ℝ), mul_comm 3, pow_mul, pow_succ (40000:ℝ) 2050] at r
  rw [one_div, inv_pow]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (40000:ℝ)^2050 by positivity)
  conv_rhs => rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity),one_mul]
  linarith only [r]

theorem retainedTree (k : ℕ) (hk : 21000000000 ≤ k) :
    BookProof (.host k k (9999/20000) ((3539/1000:ℝ)^k)) := by
  let u := (3539/1000:ℝ)^k
  have hu : 0 < u := by unfold u; positivity
  apply BookProof.trim (p := 4999/10000+1/40000) (A := u/40000) (B := u)
  · apply BookProof.stop (b := 1000000000/477828119) (.flip secondPage)
      (by exact lt_of_lt_of_le (by norm_num) factorLarge) endPrice
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · positivity
    · exact hu
    · have h := treeMargin k hk
      rw [show drbRed = (1000/291:ℝ)^(1+1) by norm_num [drbRed],
        show drbBlue = (500000000/373356269:ℝ)^(1+1)*(1000000000/477828119) by
          norm_num [drbBlue], mul_pow _ (1000000000/477828119:ℝ)] at h
      rw [mul_assoc (100000*pageFactor^(1+1)*((1000/291:ℝ)^(1+1))^k)]
      exact h
  · norm_num
  · norm_num
  · exact hu
  · change u/40000 ≤ _ * u
    linarith
  · exact le_rfl

theorem certifiedDiagonal (k : ℕ) (hk : 21000000000 ≤ k) :
    (smallRamsey (k+1) (k+1):ℝ) ≤ (3539/1000:ℝ)^(k+1) := by
  apply rateFromBook (by norm_num) (by norm_num) _ (retainedTree k hk)
  have e := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3539/1000)
    (by omega : 8 ≤ k)
  linarith only [e]

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.marginScale
#print axioms DiagonalRamseyBookDescent.treeMargin
#print axioms DiagonalRamseyBookDescent.retainedTree
#print axioms DiagonalRamseyBookDescent.certifiedDiagonal
