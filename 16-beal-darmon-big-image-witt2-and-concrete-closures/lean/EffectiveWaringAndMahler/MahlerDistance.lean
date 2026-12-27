import Mathlib
import EffectiveWaringAndMahler.RadicalQuotients

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveWaringAndMahler.MahlerDistance

/-- Distance in units of one integer. The numerator is the smaller adjacent gap. -/
noncomputable def nearDistance (k : ℕ) : ℝ :=
  (min (PowerLists.residue k) (2^k-PowerLists.residue k) : ℕ) / (2:ℝ)^k

theorem adjacentLower (abc : Interfaces.EffectiveABC) {ε : ℝ} (hp : 0 < ε) (hs : ε < 1)
    {k t d : ℕ} (hk : Interfaces.cutoffIndex (ε/5) < k)
    (a : RadicalQuotients.Adjacent k t d) :
    (1-ε)^k / 6 < (d : ℝ) / (2:ℝ)^k := by
  have hd := a.gapPos
  have hk' : (0:ℝ) < k := by exact_mod_cast Nat.zero_lt_of_lt hk
  have h := RadicalQuotients.logGap abc (by positivity) hk a
  have ht : 0 < 1-ε := by linarith
  have hε := Real.log_lt_sub_one_of_pos ht (by linarith)
  have h5 := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 5) (by norm_num)
  have h1 : Real.log (1-ε)+(ε/5)*Real.log 5 < 0 := by nlinarith
  rw [div_lt_div_iff₀ (by norm_num) (by positivity),mul_comm (d:ℝ)]
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rw [Real.log_pow (5:ℝ)] at h
  linarith only [h,mul_neg_of_pos_of_neg hk' h1]

theorem nearLower (abc : Interfaces.EffectiveABC) {ε : ℝ} (hp : 0 < ε) (hs : ε < 1)
    {k : ℕ} (hk : Interfaces.cutoffIndex (ε/5) < k) :
    (1-ε)^k / 6 < nearDistance k := by
  obtain ⟨a,b⟩ := RadicalQuotients.bothSides (Nat.zero_lt_of_lt hk)
  unfold nearDistance
  rcases le_total (PowerLists.residue k) (2^k-PowerLists.residue k) with h|h
  · rw [min_eq_left h]
    exact adjacentLower abc hp hs hk a
  · rw [min_eq_right h]
    exact adjacentLower abc hp hs hk b

def mahlerLimit := max 32 (Interfaces.binaryIterate 5 (10^15 * (1+40)))

theorem explicitIndex :
    Interfaces.cutoffIndex ((1/8:ℝ)/5) = Interfaces.binaryIterate 5 (10^15 * (1+40)) := by
  have h : ⌈1 / ((1/8:ℝ)/5)⌉₊ = 40 := by
    rw [show 1 / ((1/8:ℝ)/5) = ((40:ℕ):ℝ) by norm_num,Nat.ceil_natCast]
  unfold Interfaces.cutoffIndex
  rw [h]

theorem geometricSlack {k : ℕ} (hk : 32 ≤ k) :
    (13/16:ℝ)^k < (1-1/8:ℝ)^k / 6 := by
  rw [lt_div_iff₀ (by norm_num)]
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ,pow_succ]
    linarith [show (0:ℝ) < (1-1/8:ℝ)^n by positivity]

theorem overThreeQuarters (abc : Interfaces.EffectiveABC) {k : ℕ} (hk : mahlerLimit < k) :
    (3/4+1/16:ℝ)^k < nearDistance k := by
  have h1 := (le_max_left _ _).trans_lt hk
  have h2 := (le_max_right _ _).trans_lt hk
  rw [show (3/4+1/16:ℝ) = 13/16 by norm_num]
  rw [← explicitIndex] at h2
  exact (geometricSlack h1.le).trans (nearLower abc (by norm_num) (by norm_num) h2)

theorem secondSlack {k : ℕ} (hk : 32 ≤ k) :
    (3:ℝ)^k + 2^k < (13/4:ℝ)^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ,pow_succ,pow_succ]
    linarith [show (0:ℝ) < 2^n by positivity,show (0:ℝ) < 3^n by positivity]

theorem strongCriterion (abc : Interfaces.EffectiveABC) {k : ℕ} (hk : mahlerLimit < k) :
    PowerLists.whole k + 1 < 2^k - PowerLists.residue k := by
  have hd := overThreeQuarters abc hk
  have hs := secondSlack ((le_max_left _ _).trans_lt hk).le
  unfold nearDistance at hd
  rw [lt_div_iff₀ (by positivity)] at hd
  have hb : (3:ℝ)^k+2^k < (2:ℝ)^k*((2^k-PowerLists.residue k : ℕ) : ℝ) := by
    refine hs.trans (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (min_le_right (PowerLists.residue k) _)) (by positivity)))
    rw [mul_comm ((2:ℝ)^k)]
    rw [← mul_pow,show (3/4+1/16:ℝ)*2 = 13/8 by norm_num] at hd
    calc
      _ = (13/8:ℝ)^k * 2^k := by rw [← mul_pow];norm_num
      _ < _ := mul_lt_mul_of_pos_right hd (by positivity)
  have hn : 3^k+2^k < 2^k*(2^k-PowerLists.residue k) := by exact_mod_cast hb
  have hu : 2^k * PowerLists.whole k ≤ 3^k := Nat.mul_div_le _ _
  exact Nat.lt_of_mul_lt_mul_left (by rw [mul_add,mul_one];exact
    (Nat.add_le_add_right hu _).trans_lt hn : 2^k * (PowerLists.whole k+1) < _)

theorem exceptionCeiling (abc : Interfaces.EffectiveABC) {k : ℕ}
    (h : 2^k-PowerLists.residue k ≤ PowerLists.whole k+1) : k ≤ mahlerLimit := by
  by_contra! hn
  exact (strongCriterion abc hn).not_ge h

set_option maxRecDepth 4096 in
theorem sharpRate :
    Real.log (9/4) / Real.log 3 < 739/1000 ∧ (739:ℝ)/1000 < 3/4 := by
  have h : (9/4:ℝ)^65 < (3:ℝ)^48 := by norm_num
  have hpos : (0:ℝ) < (9/4:ℝ)^65 := by positivity
  have hl := Real.log_lt_log hpos h
  rw [Real.log_pow,Real.log_pow] at hl
  norm_num at hl
  have hp : 0 < Real.log 3 := Real.log_pos (by norm_num)
  constructor
  · rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
    linarith
  · norm_num

end EffectiveWaringAndMahler.MahlerDistance

#print axioms EffectiveWaringAndMahler.MahlerDistance.adjacentLower
#print axioms EffectiveWaringAndMahler.MahlerDistance.nearLower
#print axioms EffectiveWaringAndMahler.MahlerDistance.explicitIndex
#print axioms EffectiveWaringAndMahler.MahlerDistance.geometricSlack
#print axioms EffectiveWaringAndMahler.MahlerDistance.overThreeQuarters
#print axioms EffectiveWaringAndMahler.MahlerDistance.secondSlack
#print axioms EffectiveWaringAndMahler.MahlerDistance.strongCriterion
#print axioms EffectiveWaringAndMahler.MahlerDistance.exceptionCeiling
#print axioms EffectiveWaringAndMahler.MahlerDistance.sharpRate
