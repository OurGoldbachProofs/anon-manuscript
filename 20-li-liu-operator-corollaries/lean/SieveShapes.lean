import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SieveShapes

noncomputable def cost (s j t : ℝ) : ℝ := s - 1 - j/3 + t/14

noncomputable def pair (s : ℝ) : ℝ := s*(s-1)/2

noncomputable def triple (s : ℝ) : ℝ := s*(s-1)*(s-2)/6

theorem starBound (s j t : ℝ) (hj : j ≤ pair s) (ht : triple (s-1) ≤ t) :
    (s-1)*(s-9)*(s-10) ≤ 84*cost s j t := by
  unfold cost
  unfold pair at hj
  unfold triple at ht
  linarith

theorem integralSign (s : ℕ) (hs : 1 ≤ s) :
    (0:ℝ) ≤ ((s:ℝ)-1)*(s-9)*(s-10) := by
  have h1 : 0 ≤ (s:ℝ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast hs)
  rw [mul_assoc]
  refine mul_nonneg h1 ?_
  by_cases h : s ≤ 9
  · have z : (s:ℝ) ≤ 9 := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have z : (10:ℝ) ≤ s := by exact_mod_cast (show 10 ≤ s by omega)
    exact mul_nonneg (by linarith) (by linarith)

theorem shortSign (k : ℕ) (j t : ℝ) (hk : 6 ≤ k)
    (hj : j ≤ pair k) (ht : triple ((k:ℝ)-1) ≤ t) :
    0 ≤ cost k j t := by
  linarith only [integralSign k (by omega), starBound k j t hj ht]

theorem conflictQuadratic (s r : ℝ) :
    (s-1)*cost s (pair s-r) (triple s-pair (s-1)+pair (s-1-r)) =
    (s-1-r)*cost s (pair s) (triple s) +
    r*cost s (pair (s-1)) (triple (s-1)) -
    (s-1)*r*(s-1-r)/28 := by
  unfold cost pair triple
  ring

theorem twoEnds (s r t B : ℝ) (hs : 1 < s)
    (hr : 0 ≤ r) (h : r ≤ s-1)
    (ht : t ≤ triple s - pair (s-1) + pair (s-1-r))
    (h₀ : cost s (pair s) (triple s) ≤ B)
    (h₁ : cost s (pair (s-1)) (triple (s-1)) ≤ B) :
    cost s (pair s-r) t ≤ B := by
  have hp := sub_pos.mpr hs
  have hq := sub_nonneg.mpr h
  have e : cost s (pair s-r) t ≤
      cost s (pair s-r) (triple s - pair (s-1) + pair (s-1-r)) := by
    unfold cost
    linarith
  apply le_trans e
  apply le_of_mul_le_mul_left _ hp
  rw [conflictQuadratic]
  have hx : 0 ≤ (s-1)*r*(s-1-r)/28 := by positivity
  linarith only [hx, mul_le_mul_of_nonneg_left h₀ hq, mul_le_mul_of_nonneg_left h₁ hr]

theorem triangle (s : ℝ) :
    pair (s-1) - pair (s-4) ≤ 3*(s-2)-2 := by
  unfold pair
  linarith

theorem sixTop (j t r : ℝ) (hj : j ≤ 15) (ht : 10-r ≤ t) (hr : 0 ≤ r) :
    -cost 6 j t ≤ r := by unfold cost; linarith

theorem discreteBarrier (x y z c : ℝ) (h : x-2*y+z = c)
    (hx : |x| ≤ c/5) (hy : |y| ≤ c/5) (hz : |z| ≤ c/5)
    (hc : 0 < c) : False := by
  linarith [(abs_le.mp hx).2, (abs_le.mp hy).1, (abs_le.mp hz).2]

end SieveShapes
#print axioms SieveShapes.starBound
#print axioms SieveShapes.integralSign
#print axioms SieveShapes.shortSign
#print axioms SieveShapes.conflictQuadratic
#print axioms SieveShapes.twoEnds
#print axioms SieveShapes.triangle
#print axioms SieveShapes.sixTop
#print axioms SieveShapes.discreteBarrier
