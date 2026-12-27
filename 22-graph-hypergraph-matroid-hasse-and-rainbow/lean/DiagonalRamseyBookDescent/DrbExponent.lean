import Mathlib
import DiagonalRamseyBookDescent.DrbReceipt
import DiagonalRamseyBookDescent.DrbSmallGreedy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

set_option maxRecDepth 6000
set_option exponentiation.threshold 4096

attribute [local irreducible] pageFactor

noncomputable def drbScale : ℝ := 100000 * pageFactor^2 * 20000^2050

noncomputable def drbRed : ℝ := 1000000/84681

noncomputable def drbBlue : ℝ := (250000000000000000/139394903601600361)*(1000000000/477828119)

attribute [local irreducible] drbScale

theorem scalePos : 0 < drbScale := by unfold drbScale pageFactor; positivity

theorem priceOrder : 1 ≤ drbBlue ∧ drbBlue ≤ drbRed := by
  norm_num [drbBlue,drbRed]

theorem cubeCost :
    drbRed*drbBlue * (1+1/100000) < (3539/1000:ℝ)^3 := by
  norm_num [drbRed,drbBlue]

theorem denseCube {g : SmallColor} {S : Finset ℕ} {k l : ℕ}
    (hg : smallSym g) (bad : ¬smallGood g S (k+1) (l+1)) (h0 : 0 < S.card)
    (he : (4999/10000+1/20000)*(S.card:ℝ)^2 ≤ redCount g S) :
    (S.card:ℝ)^3 ≤ drbScale * drbRed^k * drbBlue^l := by
  have pd : 0 < pageFactor^2 := pow_pos (lt_of_lt_of_le (by norm_num) factorLarge) _
  have h := largeLine (δ := 1/20000) (b := 1000000000/477828119) finalPage pd hg bad endPrice
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 he
  change (1/20000:ℝ)^2050 * (S.card:ℝ)^3 ≤ 100000*pageFactor^2*drbRed^k*drbBlue^l at h
  rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity)] at h
  unfold drbScale
  exact h.trans_eq (by ring)

theorem noCliqueCube {g : SmallColor} {S : Finset ℕ} {k l : ℕ} (hg : smallSym g)
    (bad : ¬smallGood g S (k+1) (l+1)) (hl : l ≤ k) :
    (S.card:ℝ)^3 ≤ drbScale*drbRed^k*drbBlue^l := by
  obtain ⟨hb, hbr⟩ := priceOrder
  have hp := zero_lt_one.trans_le hb
  have hr := hp.trans_le hbr
  by_cases hs : (S.card:ℝ) < 10000
  · have lb : (10000:ℝ)^3 ≤ drbScale := by
      have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 20000) factorLarge 2
      have b := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 20000) (n := 2050)
      unfold drbScale
      calc
        _ ≤ 100000 * (20000:ℝ)^2 * 1 := by norm_num
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left a (by norm_num)) b zero_le_one
          (by exact mul_nonneg (by norm_num) (sq_nonneg _))
    have ds : 0 < drbScale := lt_of_lt_of_le (by norm_num) lb
    calc
      _ ≤ (10000:ℝ)^3 := by gcongr
      _ ≤ drbScale * 1 * 1 := by simpa using lb
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (one_le_pow₀ (hb.trans hbr)) ds.le)
        (one_le_pow₀ hb) zero_le_one (mul_nonneg ds.le (pow_nonneg hr.le _))
  push Not at hs
  have h0 : 0 < S.card := by exact_mod_cast (show (0:ℝ) < S.card by linarith)
  rcases denseAlternative (p := 4999/10000) (δ := 1/20000) g
    (show (1:ℝ) ≤ (1-2*(4999/10000+1/20000))*S.card by linarith only [hs]) with he|he
  · exact denseCube hg bad h0 he
  refine (denseCube (swapSymm hg) (swapBad bad) h0 he).trans ?_
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [pow_add,pow_add]
  have h1 := pow_le_pow_left₀ hp.le hbr i
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ drbScale*drbRed^l*drbBlue^l from
    mul_nonneg (mul_nonneg scalePos.le (pow_nonneg hr.le _)) (pow_nonneg hp.le _))
  linarith only [h2]

theorem scaleRatio : drbScale ≤ (10:ℝ)^21000 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 20000)
    (by norm_num : (20000:ℝ) ≤ 10^5) 4100
  unfold drbScale pageFactor
  calc
    _ = 10^15 * (20000:ℝ)^4100 := by
      rw [mul_pow,← pow_mul,show 4100 = 1025*2+2050 by decide,pow_add]
      ring
    _ ≤ 10^15 * (10^5:ℝ)^4100 := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by rw [← pow_mul,← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)

theorem blockGrowth {k : ℕ} (hk : 21000000000 ≤ k) :
    drbScale ≤ (1+1/100000:ℝ)^k := by
  have e : (10:ℝ) ≤ (1+1/100000:ℝ)^1000000 := by
    refine le_trans ?_ (one_add_mul_le_pow (a := (1:ℝ)/100000) (by norm_num) 1000000)
    norm_num
  refine scaleRatio.trans ((pow_le_pow_left₀ (by norm_num) e 21000).trans ?_)
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) hk

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.scalePos
#print axioms DiagonalRamseyBookDescent.priceOrder
#print axioms DiagonalRamseyBookDescent.cubeCost
#print axioms DiagonalRamseyBookDescent.denseCube
#print axioms DiagonalRamseyBookDescent.noCliqueCube
#print axioms DiagonalRamseyBookDescent.scaleRatio
#print axioms DiagonalRamseyBookDescent.blockGrowth
