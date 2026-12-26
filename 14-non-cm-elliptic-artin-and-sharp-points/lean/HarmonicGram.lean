import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace HarmonicGram
open Finset

def two (z : ℝ) := 12*z - 2
def four (z : ℝ) := 80*z^2 - 48*z + 3
def six (z : ℝ) := 448*z^3 - 480*z^2 + 120*z - 4
def eight (z : ℝ) := 2304*z^4 - 3584*z^3 + 1680*z^2 - 240*z + 5

-- Moments of the two squared projections onto a common unit vector.
-- The form acts on vectors of coefficients, starting at degree zero.
noncomputable def pairing (z a b c d u v w r : ℝ) :=
  a*u + (a*v+b*u)/6 + (a*w+c*u)/16 + (a*r+d*u)/32 +
  b*v*(z/24+1/48) + (b*w+c*v)*(z/40+1/160) +
  c*w*(z^2/240+z/80+1/640) + (b*r+d*v)*(z/64+1/384) +
  (c*r+d*w)*(z^2/224+3*z/448+1/1792) +
  d*r*(z^3/1792+15*z^2/3584+45*z/14336+5/28672)

theorem gramTwo (z : ℝ) :
    2*pairing z (-2) 12 0 0 (-2) 12 0 0 = two z := by
  unfold pairing two
  ring

theorem gramFour (z : ℝ) :
    3*pairing z 3 (-48) 80 0 3 (-48) 80 0 = four z := by
  unfold pairing four
  ring

theorem gramSix (z : ℝ) :
    4*pairing z (-4) 120 (-480) 448 (-4) 120 (-480) 448 = six z := by
  unfold pairing six
  ring

theorem orthogonal (z a b c : ℝ) :
    pairing z (-4) 120 (-480) 448 a b c 0 = 0 ∧
    pairing z 3 (-48) 80 0 a b 0 0 = 0 := by
  unfold pairing
  constructor <;> ring

theorem gramPositive {ι κ : Type} (s : Finset ι) (t : Finset κ) (w : ι → ℝ)
    (μ : κ → ℝ) (hμ : ∀ k ∈ t, 0 ≤ μ k) (Z : ι → ι → ℝ)
    (v : ι → κ → ℝ) (h : ∀ i ∈ s, ∀ j ∈ s, Z i j = ∑ k ∈ t, μ k * v i k * v j k) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * Z i j := by
  have he : (∑ i ∈ s, ∑ j ∈ s, w i * w j * Z i j) =
      ∑ k ∈ t, μ k * (∑ i ∈ s, w i * v i k)^2 := by
    simp_rw [sq, sum_mul, mul_sum]
    rw [sum_comm (s := t)]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm (s := t)]
    refine sum_congr rfl fun j hj => ?_
    rw [h i hi j hj, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [he]
  exact sum_nonneg fun k hk => mul_nonneg (hμ k hk) (sq_nonneg _)

theorem splitKernel (z : ℝ) :
    4*z^2-z = four z/20 + 7*two z/60 + 1/12 := by
  unfold four two
  ring

theorem extension (z u : ℝ) :
    (4*z^2-z)*(1+u*z) = (1/12+u/16) +
       (7/60+u*42/560)*two z + (1/20+u*23/560)*four z + u/112*six z := by
  unfold two four six
  ring

theorem diagonalPenalty (u : ℝ) (hu : 0 ≤ u) :
    72 ≤ 2*(3+3*u)/(1/12+u/16) := by
  rw [le_div_iff₀ (by positivity)]
  linarith

-- The primal restriction and the two integral dual charts.
theorem angle (x m s t : ℝ) (hm : 0 < m) (hs : m ≤ s)
    (hl : -x ≤ 2*t) (hu : 2*t ≤ x) : t^2/s ≤ x^2/(4*m) := by
  have h : 4*t^2 ≤ x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h hm.le, mul_le_mul_of_nonneg_left hs (sq_nonneg x)]

theorem strip (m M s p : ℝ) (n : ℤ) (hm : 0 < m) (hl : m ≤ s) (hu : s ≤ M)
    (hp : 98696/10000 ≤ p^2) (hp' : p^2 ≤ 98697/10000) :
    98696/10000*n^2/M ≤ (p*n)^2/s ∧ (p*n)^2/s ≤ 98697/10000*n^2/m := by
  have hs : 0 < s := by linarith
  rw [mul_pow]
  constructor <;> gcongr

end HarmonicGram

#print axioms HarmonicGram.gramTwo
#print axioms HarmonicGram.gramFour
#print axioms HarmonicGram.gramSix
#print axioms HarmonicGram.orthogonal
#print axioms HarmonicGram.gramPositive
#print axioms HarmonicGram.splitKernel
#print axioms HarmonicGram.extension
#print axioms HarmonicGram.diagonalPenalty
#print axioms HarmonicGram.angle
#print axioms HarmonicGram.strip
