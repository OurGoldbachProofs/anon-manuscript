import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ArtinPrimeDistribution.Switching

/-- The half-weight detects the remainder that must be switched to a triple product. -/
theorem half_weight (u v : ℕ) (h : 0 < u) (hv : v ≤ 2) :
    (2 : ℤ) - u - (if u = 1 ∧ v = 2 then 1 else 0) ≤
      (if u + v ≤ 2 then 2 else 0) := by
  split_ifs <;> omega

theorem two_large (y a b c : ℚ) (hy : 1 < 3*y)
    (ha : y ≤ a) (hb : y ≤ b) (hc : y ≤ c) : 1 < a+b+c := by linarith

theorem switch_region {u v w : ℚ} (hu : 1/10 ≤ u) (hv : 7/20 ≤ v)
    (hw : v ≤ w) (hs : u+v+w = 1) :
    u ≤ 3/10 ∧ v ≤ (1-u)/2 ∧ w ≤ 11/20 := by
  constructor
  · linarith
  constructor <;> linarith

/-- The single non-abelian small test that can be unavoidable. -/
theorem survival_floor {b : ℚ} (hb : 3 ≤ b) : (2 : ℚ)/3 ≤ 1-1/b := by
  have h : 1/b ≤ (1 : ℚ)/3 := one_div_le_one_div_of_le (by norm_num) hb
  linarith

/-- Numerical bounds in units of the shifted singular series. -/
theorem margin (D S J c : ℚ)
    (hd : 5600/1000 ≤ D) (hs : S ≤ 4590/1000)
    (hj : J ≤ 370/1000) (hc : 2/3 ≤ c) :
    1/50 < c*(D-S) - J/(57/100) := by
  have h := mul_le_mul hc (show (101 : ℚ)/100 ≤ D-S by linarith)
    (by norm_num) (by linarith)
  linarith

theorem failed_half :
    (2 : ℚ)/3 * (5605/1000 - 4586/1000) - (369/1000)/(1/2) < 0 := by
  norm_num

/-- The upper-switch level and the small prime variable fit the sieve factorization. -/
theorem level : (57 : ℚ)/100 < 7/12 ∧ (3 : ℚ)/10 < 1/3 := by norm_num

/-- Positive lower bound after removing two disjointly estimated sources of loss. -/
theorem combine (A B C E F X : ℝ) 
    (h : X/50 < A - B/2 - C/2)
    (he : E ≤ X/200) (hf : F ≤ X/200) :
    X/100 < A - B/2 - C/2 - E - F := by linarith

end ArtinPrimeDistribution.Switching
