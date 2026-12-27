import Mathlib
import DiagonalRamseyBookDescent.DrbDiagonal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

theorem raisedBinomial (l j : ℕ) (hl : 3*j ≤ l) :
    (4:ℝ)^l*(7/4:ℝ)^j ≤ (2*(l:ℝ)+1)*(((l+j+l).choose (l+j)):ℝ) := by
  induction j with
  | zero =>
    have h := (smallGreedyDiagonal l).1
    rw [smallGreedyIndex] at h
    simpa using (show (4:ℝ)^l ≤ (2*(l:ℝ)+1)*(((l+l).choose l):ℝ) by exact_mod_cast h)
  | succ j ih =>
    have h0 := ih (by omega)
    have a : ((l+j+l:ℕ)+1:ℝ) * (((l+j+l).choose (l+j)):ℝ) =
        (((l+j+l+1).choose (l+j+1)):ℝ) * ((l+j:ℕ)+1:ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (l+j+l) (l+j)
    have b : 3*((j:ℝ)+1) ≤ (l:ℝ) := by exact_mod_cast hl
    have e : (7/4:ℝ)*(((l+j+l).choose (l+j)):ℝ) ≤
        (((l+j+l+1).choose (l+j+1)):ℝ) := by
      push_cast at a
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < l+j+1 by positivity)
      linarith only [a,mul_le_mul_of_nonneg_right b
        (Nat.cast_nonneg (α := ℝ) ((l+j+l).choose (l+j)))]
    rw [pow_succ,← mul_assoc, Nat.add_succ l j, Nat.succ_add]
    exact (mul_le_mul_of_nonneg_right h0 (by norm_num : (0:ℝ) ≤ 7/4)).trans (by
      rw [mul_assoc, mul_comm _ (7/4:ℝ)]
      exact mul_le_mul_of_nonneg_left e (by positivity))

theorem ratioPrice (l j : ℕ) (h : 3*j ≤ l) :
    ((1+1/100000)*drbRed)^(l+j) * drbBlue^l * ((102/100:ℝ)^(l+j))^3 ≤
      ((4:ℝ)^l*(7/4:ℝ)^j)^3 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  let x := (1+1/100000)*drbRed
  have p : x^4*drbBlue^3*((102/100:ℝ)^4)^3 ≤ ((4:ℝ)^3*(7/4))^3 := by
    norm_num [x,drbRed,drbBlue]
  have q : x*drbBlue*(102/100:ℝ)^3 ≤ (4:ℝ)^3 := by norm_num [x,drbRed,drbBlue]
  have xp : 0 < x := by norm_num [x,drbRed]
  have yp := zero_lt_one.trans_le priceOrder.1
  have t := mul_le_mul (pow_le_pow_left₀ (by positivity) p j) (pow_le_pow_left₀ (by positivity) q r)
    (by positivity) (by positivity)
  rw [show 3*j+r+j = 4*j+r by omega]
  simp only [pow_add,pow_mul,mul_pow] at t ⊢
  unfold x at t
  generalize (102/100:ℝ) = v at t ⊢
  generalize (7/4:ℝ) = b at t ⊢
  generalize (4:ℝ) = a at t ⊢
  convert t using 1 <;> ring

theorem ratioOverhead (k l : ℕ) (hl : l ≤ k) (hk : 21000000000 ≤ k) :
    2*(2*(l:ℝ)+1)*(101/100:ℝ)^k ≤ (102/100:ℝ)^k := by
  have e : 1+(k:ℝ)/250 ≤ (1+1/250:ℝ)^k := by
    simpa only [div_eq_mul_inv,one_mul] using
      one_add_mul_le_pow (a := (1:ℝ)/250) (by norm_num) k
  have b : (21000000000:ℝ) ≤ k := by exact_mod_cast hk
  have c : (l:ℝ) ≤ k := by exact_mod_cast hl
  have d : 2*(2*(l:ℝ)+1) ≤ (1+(k:ℝ)/250)^2 := by
    nlinarith only [b,c,mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) k)]
  have f := d.trans (pow_le_pow_left₀ (by positivity) e 2)
  refine (mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ (101/100:ℝ)^k)).trans ?_
  rw [← pow_mul,mul_comm k,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem weightedSavings (k l : ℕ) (hk : 21000000000 ≤ k) (hl : l ≤ k)
    (hkl : 3*k ≤ 4*l) {g : SmallColor} {S : Finset ℕ} (hg : smallSym g)
    (bad : ¬smallGood g S (k+1) (l+1)) :
    (S.card:ℝ) * (2*(101/100:ℝ)^k) ≤ ((k+l).choose k:ℝ) := by
  have hb := badCube hg bad hl hk
  have ov := ratioOverhead k l hl hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hj : 3*j ≤ l := by omega
  have a := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ ((102/100:ℝ)^(l+j))^3 by positivity)
  have ck := a.trans (ratioPrice l j hj)
  rw [← mul_pow] at ck
  have big := le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity) ck
  have est := (mul_le_mul_of_nonneg_left ov (Nat.cast_nonneg (α := ℝ) S.card)).trans
    (big.trans (raisedBinomial l j hj))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*l+1 by positivity)
  linarith only [est]

theorem uniformSavings (k l : ℕ) (hk : 21000000000 ≤ k) (hl : l ≤ k) (hkl : 3*k ≤ 4*l) :
    (smallRamsey (k+1) (l+1):ℝ) * (101/100:ℝ)^k ≤ ((k+l).choose k:ℝ) := by
  let U := ((k+l).choose k:ℝ) / (2*(101/100:ℝ)^k)
  have p : (0:ℝ) < 2*(101/100:ℝ)^k := by positivity
  have allS : ∀ g : SmallColor, smallSym g → ∀ S : Finset ℕ, ¬smallGood g S (k+1) (l+1) →
      (S.card:ℝ) ≤ U := fun _ hg _ bad => (le_div_iff₀ p).mpr (weightedSavings k l hk hl hkl hg bad)
  have one : 1 ≤ U := by
    have bt : ¬smallGood (fun _ _ => true) {0} (k+1) (l+1) := by
      rintro (⟨T,hT,hc,_⟩|⟨T,hT,hc,_⟩) <;>
        have t := Finset.card_le_card hT <;> rw [Finset.card_singleton] at t <;> omega
    simpa only [Finset.card_singleton,Nat.cast_one] using allS _ (fun _ _ => rfl) _ bt
  have h := ramseyFromBound (zero_le_one.trans one) allS
  have hh := (le_div_iff₀ p).mp (show (smallRamsey (k+1) (l+1):ℝ)/2 ≤ U by
    linarith only [one,h])
  linarith only [hh]

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.raisedBinomial
#print axioms DiagonalRamseyBookDescent.ratioPrice
#print axioms DiagonalRamseyBookDescent.ratioOverhead
#print axioms DiagonalRamseyBookDescent.weightedSavings
#print axioms DiagonalRamseyBookDescent.uniformSavings
