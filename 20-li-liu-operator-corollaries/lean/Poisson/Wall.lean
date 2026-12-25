import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace Poisson

noncomputable def wall (k : ℝ) : ℝ := Real.sqrt (k^2+2) - k

theorem wallRoot (k : ℝ) (hk : 0 < k) :
    0 < wall k ∧ wall k ^ 2 + 2*k*wall k = 2 := by
  unfold wall
  have he := Real.sq_sqrt (show 0 ≤ k^2+2 by positivity)
  constructor
  · nlinarith only [he, hk, Real.sqrt_nonneg (k^2+2)]
  · nlinarith only [he]

theorem young (u v x k : ℝ) (hx : 0 < x) (hk : 0 < k) :
    2*u*v ≤ wall k/x*u^2+x/wall k*v^2 := by
  have hc := (wallRoot k hk).1
  field_simp
  nlinarith only [sq_nonneg (wall k*u-x*v)]

theorem budget (k s : ℝ) (hk : 0 < k) :
    k*(1-s)+s/wall k+wall k*(1-s)/2 = 1/wall k := by
  obtain ⟨hc,he⟩ := wallRoot k hk
  field_simp
  linear_combination (1-s) * he

theorem flatOptimal (k c : ℝ) (hk : 0 < k) :
    (2*k+2*c)/(2+c^2) ≤ 1/wall k := by
  obtain ⟨hc,he⟩ := wallRoot k hk
  apply (div_le_div_iff₀ (by positivity : 0 < 2+c^2) hc).mpr
  nlinarith only [he, sq_nonneg (c-wall k)]

theorem soExponent : wall 2 / (2-2*wall 2) = 1/Real.sqrt 6 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have ht : 0 < Real.sqrt 6 := by positivity
  have hu : Real.sqrt 6 < 3 := by nlinarith only [hs,ht]
  have h : wall 2 = Real.sqrt 6 - 2 := by norm_num [wall]
  rw [h]
  apply (div_eq_div_iff (by linarith) ht.ne').mpr
  nlinarith only [hs]

theorem uspRoot : wall (5/2) = (Real.sqrt 33-5)/2 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)
  obtain ⟨hp,he⟩ := wallRoot (5/2) (by norm_num)
  nlinarith only [he,hp,hs,Real.sqrt_nonneg 33]

/-- With the Schur multiplier m, the reflected two-point estimate is
    a square after clearing positive denominators. -/
theorem pairedSquare (u v k l z : ℝ) :
    (u^2*l+v^2*k-u*v)*(2*k+z)*(2*l*z+1) -
      (4*k*l-1)*(u^2*(2*l*z+1)+v^2*z*(2*k+z))/2 =
      (u*(2*l*z+1)-v*(2*k+z))^2/2 := by ring

def trial (k c : ℚ) : ℚ := (2+c^2)/(2*k+2*c)

theorem projected :
    let b : ℚ := 186141/500000
    let v : ℚ := 280777/500000
    trial (5/2) (9307/25000) < b ∧ b < 2/5 ∧
      b < 84308/(100000+3*42154) ∧ b < (2*10931-10000)/(10000+2*10931) ∧
      b < 59308/(100000+2*29654) ∧
      trial (3/2) (11231/20000) < v ∧ v < (2*17808-10000)/(10000+2*17808) ∧
      v < 12808/(10000+2*6404) := by decide +kernel

#print axioms wallRoot
#print axioms young
#print axioms budget
#print axioms flatOptimal
#print axioms soExponent
#print axioms uspRoot
#print axioms pairedSquare
#print axioms projected
end Poisson
