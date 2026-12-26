import Poisson.Variable
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 60000
namespace Poisson.Mixed
open Poisson.Integrals
namespace Regional
def loA : ℕ := 874421027792036212435784114314220314560800121074328984680839938652957199885770600790349451715382
def loB : ℕ := 640324324468946992880852618786282636261915672826353004193617880935562423691046868822790582132362
def loC : ℕ := 837449860034331348975995618814147001428894663933688323720891898787181922328334558492395845329413
def loD : ℕ := 764612133844880966225898395387474398817363657268076770272774017565535196652563757742112009707606
def loE : ℕ := 798367711126602530151584806201732862198296909889965369602090820040105083214163358771246556986894
def loF : ℕ := 827051309147443627185830387628010029459619110873228126051040168683899115251272072121784726637568

def down (k : ℕ) := (k:ℚ)/10^96
def up (k : ℕ) := ((k:ℚ)+1)/10^96
def roots (n d v : ℕ) := decide (0 < v ∧ 0 < n ∧ n < d ∧
  v^625*d^121 ≤ (10^96:ℕ)^625*n^121 ∧ (10^96:ℕ)^625*n^121 < (v+1)^625*d^121)
def high (x : ℚ) (k : ℕ) := upper 1 x (down k) (up k)
def lowVal (x : ℚ) (k : ℕ) := -high (-x) k
def invert (x : ℚ) (k : ℕ) := upper 1 x (1/up k) (1/down k)
theorem powers :
    roots 1 2 loA = true ∧ roots 1 10 loB = true ∧ roots 2 5 loC = true ∧
    roots 1 4 loD = true ∧ roots 5 16 loE = true ∧ roots 3 8 loF = true := by decide +kernel

/-- Marked pairs on the given strip cannot enter any of the other groups. -/
theorem disjoint (y z s b : ℝ) (h : y+z=1-b) (hd : 0 < y-z)
    (he : y-z < b/5) (h₁ : 1/4 < b) (h₂ : b < 5/16)
    (hs : s < b) (hl : 0 ≤ s) :
    s < z ∧ z < y ∧ 1/3 < y ∧ y < 2/5 ∧ 11/16 < y+z+s ∧ y+z+s < 1 ∧
    1/100 < y*z/10 := by
  have hz : 5/16 < z := by linarith
  have hy : 11/32 < y := by linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  nlinarith [mul_pos (sub_pos.mpr hz) (sub_pos.mpr hy)]

theorem lowerStrip (y s t : ℝ) (hy : 1/4 < y) (hy' : y < 5/16)
    (hs : s < 3/8) (ht : t < 3/8) (h : 1 ≤ y+s+t) :
    5/16 < s ∧ 5/16 < t ∧ y+s < 11/16 ∧ s-y+t < 1 ∧ s < 2*y := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem upperStrip (y s t : ℝ) (hy : 2/5 < y) (hy' : y < 1/2)
    (hs : s < 1/2) (ht : t < 1/2) (h : 1 ≤ y+s+t) :
    1/2-y < s ∧ 1/2-y < t ∧ y+s < 1 ∧ s-y+t < 1 ∧ s < 2*y := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem twoLabels (x z a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (x+z)^2 ≤ (1+b/a)*x^2+(1+a/b)*z^2 := by
  field_simp
  nlinarith only [sq_nonneg (b*x-a*z)]

theorem exchangeBound (s z y : ℝ) (hs : z ≤ s) (hz : 0 < z) (hy : 0 < y) :
    (z/y)^16 ≤ (s/y)^16 := by
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hs hy.le) _

theorem tailRatio (j u : ℝ) (hj : 20 ≤ j) (hu : u ≤ 1/5) :
    2 * u * (16+j) ≤ j+1 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 16+j by linarith)]

#print axioms powers
#print axioms disjoint
#print axioms lowerStrip
#print axioms upperStrip
#print axioms twoLabels
#print axioms exchangeBound
#print axioms tailRatio
end Regional
end Poisson.Mixed
