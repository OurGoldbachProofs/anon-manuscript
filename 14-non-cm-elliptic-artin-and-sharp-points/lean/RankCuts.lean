import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace RankCuts

theorem boundary (r g k : ℝ) (h : 0 < r+2*g) (hk : 0 < k) :
    2*g^2/(r+2*g) < 1/(2*k) ↔ 4*k*g^2-2*g < r := by
  rw [div_lt_div_iff₀ h (by positivity)]
  constructor <;> intro hp <;> linarith only [hp]

theorem five (r : ℝ) (hr : 0 < r) :
    1/4 < 2/(r+2) ↔ r < 6 := by
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  constructor <;> intro hp <;> linarith

theorem sixAndThirteen (b r : ℕ) (hb : 13 ≤ b) (hr : b ≤ r) :
    7 ≤ r - 6 ∧ 7 ≤ b := by omega

theorem twoBlocks (g h : ℝ) (hh : 0 < h) (hl : h < g) :
    8*h^2 - 2*h < h/g*(8*g^2-2*g) := by
  have hg : 0 < g := hh.trans hl
  rw [div_mul_eq_mul_div,lt_div_iff₀ hg]
  linarith only [mul_pos (mul_pos hh hg) (sub_pos.mpr hl)]

theorem pure (g h r u : ℝ) (hg : 0 < g) (hh : 0 < h) (hl : h < g)
    (hr : 8*g^2 - 2*g ≤ r) (hu : g*u ≥ h*r) :
    8*h^2 - 2*h < u := by
  refine (twoBlocks g h hh hl).trans_le ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hg]
  linarith only [hu,mul_le_mul_of_nonneg_left hr hh.le]

theorem defect (m small top kernel : ℕ)
    (hr : m ≤ top) (h : top ≤ kernel + small) : m-small ≤ kernel := by omega

theorem fraction {ι : Type} (s : Finset ι) (w x : ι → ℝ) (d : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∀ i ∈ s, x i ≤ d) :
    ∑ i ∈ s, w i * x i ≤ (∑ i ∈ s, w i)*d := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi)

theorem threeCoordinates (a b c : ℝ) (h : 0 ≤ a) (g : 0 ≤ c) (f : 0 ≤ b)
    (w : a+b+c < 2) : (a+b+c)/2 < 1 ∧ a ≤ a+b+c ∧ b ≤ a+b+c := by
  constructor
  · linarith
  · constructor <;> linarith

theorem klingen (x q : ℝ) (hq : 0 < q) :
    q ≤ x/q^8 ↔ q^9 ≤ x := by
  rw [le_div_iff₀ (by positivity)]
  ring_nf

theorem exponent (z : ℝ) : 8/9 ≤ max (1-z) (1/2+7*z/2) := by
  rw [le_max_iff]
  by_cases h : z ≤ 1/9
  · left; linarith
  · right; linarith

end RankCuts
#print axioms RankCuts.boundary
#print axioms RankCuts.five
#print axioms RankCuts.sixAndThirteen
#print axioms RankCuts.twoBlocks
#print axioms RankCuts.pure
#print axioms RankCuts.defect
#print axioms RankCuts.fraction
#print axioms RankCuts.threeCoordinates
#print axioms RankCuts.klingen
#print axioms RankCuts.exponent
