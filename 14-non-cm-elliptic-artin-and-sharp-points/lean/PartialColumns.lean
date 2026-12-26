import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace PartialColumns
open Finset

-- Centering plus a positive offset gives the one-sided second-moment bound.
theorem oneSided {ι : Type} (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (s0 : ∑ i ∈ s, w i = 1)
    (s1 : ∑ i ∈ s, w i * f i = 0) (v d c : ℝ) (hd : 0 ≤ d+c)
    (s2 : ∑ i ∈ s, w i * (f i)^2 ≤ v) :
    (∑ i ∈ s, w i * (if d ≤ f i then 1 else 0)) * (d+c)^2 ≤ v + c^2 := by
  rw [sum_mul]
  calc
    _ ≤ ∑ i ∈ s, (w i * (f i)^2 + (2*c)*(w i * f i) + c^2*w i) := by
      apply sum_le_sum
      intro i hi
      rw [show w i * (f i)^2 + 2*c*(w i*f i) + c^2*w i = w i*(f i+c)^2 by ring]
      split
      next h =>
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd (by linarith) 2) (hw i hi)
      next =>
        rw [mul_zero,zero_mul]
        exact mul_nonneg (hw i hi) (sq_nonneg _)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,s1,s0]
      linarith

theorem twoLight (p : ℝ) (h : p*(4+3/2)^2 ≤ 6+(3/2)^2) : p ≤ 3/11 := by linarith
theorem threeLight (p : ℝ) (h : p*(2+8/3)^2 ≤ 16/3+(8/3)^2) : p ≤ 4/7 := by linarith

theorem joint (a b c : ℝ) (ha : a ≤ 1/2) (hb : b ≤ 2/3) (hc : c ≤ 2/3)
    (hn : 0 ≤ (3*b+2*c)/6) :
    (1/3+a/2)*((3*b+2*c)/6) ≤ 35/108 := by
  linarith only [mul_le_mul_of_nonneg_right ha hn,hb,hc]

theorem heavy (success missed : ℕ) (h : success+missed=12)
    (hs : 10 ≤ success) : ¬ 3 ≤ missed := by omega

theorem freeCover (n : ℕ) (hn : n ≤ 9) : n-5 ≤ 2+2 := by omega

theorem transfer (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : p+q ≤ 35/108) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ 14/100 ∧ 0 ≤ b ∧ b ≤ 185/1000 ∧ p+q = a+b := by
  refine ⟨min (p+q) (14/100), p+q-min (p+q) (14/100), ?_⟩
  rcases le_total (p+q) (14/100) with h|h
  · rw [min_eq_left h]
    constructor
    · linarith
    exact ⟨h,by linarith,by linarith,by ring⟩
  · rw [min_eq_right h]
    refine ⟨by norm_num, le_rfl, ?_, ?_, ?_⟩ <;> linarith

theorem swapCounts (pairs single : ℕ) (h : 2*pairs+single ≤ 10) :
    pairs ≤ 5 ∧ (4 ≤ pairs → single ≤ 2) := by omega

theorem lineChoices (d f : ℕ) (hd : d ≤ 5) (hf : f ≤ 7)
    (hsmall : d ≤ 3 → f ≤ 4)
    (hlarge : 4 ≤ d → f ≤ 2) : d*f ≤ 16 := by
  interval_cases d <;> omega

theorem twoDoubles (a b c : ℕ) (ha : a ≤ 4) (hb : b ≤ 3) (hc : c ≤ 4) :
    a*b + c ≤ 16 := by
  exact (Nat.add_le_add (Nat.mul_le_mul ha hb) hc)

theorem smallAreas (u v r : ℝ) (hl : 5/4 ≤ u) (hs : 3*u*v ≤ 4*r)
    (hv : 3/2 ≤ v) : (23/20)^2 < r := by
  nlinarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ v by linarith),hv,hs]

theorem expenses :
    let a : ℚ := 14/100
    let b : ℚ := 185/1000
    let s : ℚ := 137/100
    let x : ℚ := 213/100
    let z : ℚ := 32/10
    35/108 < a+b ∧ 48*a^2 < s^4 ∧
    (a^3*s^4)^2*9 < 31968/10000*((31415/10000)^3/(8*(15294/1000)))^6 ∧
    a/s^2+b*(2/x) < 1/4 ∧ 3/z ≤ 2/x ∧
    3*(22/7)*b*(x^2/7) < 23/20 ∧
    3*(22/7)*b*(16*z^2/275) < 23/20 := by
  norm_num

-- A single exceptional row can kill all five edges of a star.
theorem star (i j k : Fin 6) (h : i = j ∨ i = k) :
    ∀ m : Fin 6, m ≠ j → m ≠ k → m ≠ i := by grind

end PartialColumns

#print axioms PartialColumns.oneSided
#print axioms PartialColumns.twoLight
#print axioms PartialColumns.threeLight
#print axioms PartialColumns.joint
#print axioms PartialColumns.heavy
#print axioms PartialColumns.freeCover
#print axioms PartialColumns.transfer
#print axioms PartialColumns.swapCounts
#print axioms PartialColumns.lineChoices
#print axioms PartialColumns.twoDoubles
#print axioms PartialColumns.smallAreas
#print axioms PartialColumns.expenses
#print axioms PartialColumns.star
