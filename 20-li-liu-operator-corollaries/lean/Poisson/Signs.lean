import Poisson.Dual
import Poisson.Wall
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace Poisson.Signs

open Poisson.Nest
/-- The convention at the atom s = 1/2 matters. -/
theorem endpoint :
    (∀ A : Unit → Unit → ℝ, Feasible (fun _ => 1/2) (fun _ => 1) A → value A 1 1 ≤ 0) ∧
    (∀ a : ℝ, 0 ≤ a → 1 ≤ a*a → 1 ≤ a) ∧
    ((1:ℝ)*(1:ℝ) ≥ 1) := by
  refine ⟨?_,?_,le_rfl.trans (by norm_num)⟩
  · intro A h
    have e : ∀ i j, A i j = 0 := fun i j => h.zero i j (by norm_num)
    simp [value,e]
  · intro a ha h
    nlinarith

/-- Abstract compression on the unnormalised Hermite rows X and X³−3X.
The unused rows including the constant have zero operator. -/
theorem swap (x y : ℝ) :
    2 * Real.sqrt 6 * x * y ≤ x^2 + 6*y^2 ∧
    -(x^2 + 6*y^2) ≤ 2 * Real.sqrt 6 * x * y ∧
    14/9 < 2 * Real.sqrt 6 / 3 := by
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have p := Real.sqrt_nonneg 6
  refine ⟨?_,?_,?_⟩
  · nlinarith only [sq_nonneg (x-Real.sqrt 6*y),congrArg (fun z => z*y^2) e]
  · nlinarith only [sq_nonneg (x+Real.sqrt 6*y),congrArg (fun z => z*y^2) e]
  · nlinarith only [e,p]

theorem identities (x : ℝ) :
    x*(x^3-3*x) = (x^2-1)^2-x^2-1 ∧
    (x+(x^3-3*x)/3)^2 = x^6/9 ∧
    x^6-(x*(x^2-1))^2 = 2*x^4-x^2 := by
  constructor
  · ring
  constructor <;> ring

/-- The negative-sign conditional law has second moment one.
The objective for X + H₃/3 is the signed sixth moment divided by nine. -/
theorem signUpper (m4 m6 : ℝ) (h4 : 0 ≤ m4-2+1) (h6 : 0 ≤ m6-2*m4+1) :
    (15-m6)/9 ≤ 14/9 := by linarith

/-- The plus law uses the roots of z²−6z+1=0 for z=X². -/
theorem signTight :
    let r := Real.sqrt 2
    let x := 3-2*r
    let y := 3+2*r
    let p := (2+r)/4
    let m := fun n : ℕ => p*x^n+(1-p)*y^n
    0 < x ∧ x < 1 ∧ 1 < y ∧ 0 < p ∧ p < 1 ∧ m 1 = 1 ∧
    (m 2+1)/2 = 3 ∧ (m 3+1)/2 = 15 ∧ (m 3-1)/18 = 14/9 := by
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have p := Real.sqrt_nonneg 2
  dsimp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals nlinarith only [e,p]

theorem cap (c l t V : ℝ) (hl : 0 < l) :
    c*t-l*(t^2-V) ≤ c^2/(4*l)+l*V := by
  field_simp
  nlinarith only [sq_nonneg (c-2*l*t)]

/-- A fixed completion of the square on the complement can be used for every
    smaller proportion, even when its conditional first moment is negative. -/
theorem complement (p q t z v m r : ℝ) (hq : q ≤ p) (hz : z ≤ t)
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : 0 ≤ v-m-2*r*z+(1-q)*r^2) :
    q+2*z+m ≤ v+p+2*(1-r)*t+(1-p)*r^2 := by
  nlinarith only [h,mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hr'),
    mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ 1-r^2 by nlinarith)]

theorem defect (b G B : ℝ) (hg : 0 < G) (hb : 0 < b) (hb' : b ≤ 4/9)
    (hB : B ≤ G / wall 2) :
    G-b*B > G/90 := by
  obtain ⟨hp,he⟩ := wallRoot 2 (by norm_num)
  have hl : (40:ℝ)/89 < wall 2 := by nlinarith only [hp,he]
  have h : B < 89/40*G := hB.trans_lt ((div_lt_iff₀ hp).mpr (by
    nlinarith only [mul_lt_mul_of_pos_right hl hg]))
  nlinarith only [mul_lt_mul_of_pos_left h hb, mul_le_mul_of_nonneg_right hb' hg.le]

theorem factorBudget (a b : ℝ) (h : 2 < a+b) :
    0 < (a+b)/2-1 ∧
    (a+b-1)+5/4-(a+b)/2 = (a+b)/2+1/4 ∧
    (5/2+2*(a+b-1)-a)-a = 1/2+2*b ∧
    (5/2+2*(a+b-1)-b)-b = 1/2+2*a := by
  refine ⟨by linarith,?_,?_,?_⟩ <;> ring

theorem traces (t : ℝ) :
    t*(t^3-2*t) = (t^4-3*t^2+1)+(t^2-1) ∧
    (t^2-1)^2 = 1+(t^2-1)+(t^4-3*t^2+1) ∧
    (t^3-2*t)^2 = 1+(t^2-1)+(t^4-3*t^2+1)+(t^6-5*t^4+6*t^2-1) := by
  constructor
  · ring
  constructor <;> ring

#print axioms endpoint
#print axioms swap
#print axioms identities
#print axioms signUpper
#print axioms signTight
#print axioms cap
#print axioms complement
#print axioms defect
#print axioms factorBudget
#print axioms traces
end Poisson.Signs
