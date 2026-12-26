import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.HigherDivisibility

open Finset

/-- Summation by parts including the final endpoint. -/
theorem abel_ramp (c f : ℕ → ℚ) (m : ℕ) :
    (∑ j ∈ range (m+1), c j * (f j - f (j+1))) =
      c 0 * f 0 + (∑ j ∈ range m, (c (j+1)-c j) * f (j+1)) -
      c m * f (m+1) := by
  induction m with
  | zero => simp [mul_sub]
  | succ m ih =>
    rw [sum_range_succ _ (m+1), ih, sum_range_succ]
    ring

theorem abel_cost {ι : Type*} (s : Finset ι) (p I : ι → ℚ) (r : ℚ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hb : ∀ i ∈ s, 0 ≤ I i ∧ I i ≤ r)
    (hi : ∑ i ∈ s, p i * I i = 1) :
    ∑ i ∈ s, p i * (I i)^2 ≤ r := by
  calc
    _ ≤ ∑ i ∈ s, r * (p i * I i) := by
      refine sum_le_sum fun i h => ?_
      nlinarith only [mul_le_mul_of_nonneg_left (hb i h).2
        (mul_nonneg (hp i h) (hb i h).1)]
    _ = r := by rw [← mul_sum, hi, mul_one]

theorem merged_cut (a v y d : ℚ) (ha : 2*a < 1) (h : (1-2*a)*d < 1-2*v)
    (hw : ¬ v-y < a*(1-2*y)) : d+2*y < 1 := by
  by_contra! he
  have t := mul_le_mul_of_nonneg_left he (show 0 ≤ 1-2*a by linarith)
  push Not at hw
  linarith only [t, h, hw]

theorem surviving_count (r : ℕ) (d ρ : ℚ) (hd : 0 < d) (h : ρ < 4*d)
    (he : ∃ n, r = 2*n) (hr : r ≠ 0) (mass : (r:ℚ)*d ≤ ρ) : r = 2 := by
  have lt : r < 4 := by
    by_contra! h4
    have h4' : 4 ≤ (r:ℚ) := by exact_mod_cast h4
    nlinarith
  obtain ⟨n,hn⟩ := he
  omega

def signedKernel (u v g h r s : ℚ) :=
  (u-1/3)*(v-1/3) - g*(v-1/3) - h*(u-1/3) - r - s

theorem low_pair (u v e : ℚ) :
    signedKernel u v ((u-1/3)/2+e) ((v-1/3)/2+e)
      (-e*(u-1/3)) (-e*(v-1/3)) = 0 := by
  unfold signedKernel
  ring

theorem mixed_pair (u v t r : ℚ) :
    let e := (1/3-t)/2
    signedKernel u v ((u-1/3)/2+e) 0 (-e*(u-1/3))
      ((r-1/3)*(v-t)/2 - e*(v-1/3)) = (u-r)*(v-t)/2 := by
  dsimp [signedKernel]
  ring

theorem upper_pair (u v m r : ℚ) :
    signedKernel u v 0 0 ((u-r)*(m-1/3)) ((v-1/3)*(r-1/3)) =
      (u-r)*(v-m) := by
  unfold signedKernel
  ring

theorem cross_difference (u v u' v' : ℚ) (f g : ℚ → ℚ) :
    (u*v-f u-g v) - (u'*v-f u'-g v) - (u*v'-f u-g v') +
      (u'*v'-f u'-g v') = (u-u')*(v-v') := by ring

theorem mark_four (r : ℕ) (h : 1 ≤ r ∧ r ≤ 4) (s : ℚ) :
    let e : ℚ := if r=1 then 1 else 0
    let n : ℚ := if r=1 then 0 else if r=2 then 1 else if r=3 then 3 else 7
    let b : ℚ := if r=3 then s else if r=4 then 12 else 0
    let u : ℚ := if r=3 then 2*s else 0
    12*e = 8-4*(-1:ℚ)^r-4*n+2*b-u := by
  have hr : r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
  rcases hr with h|h|h|h <;> subst r <;> norm_num

theorem dual_masses (x y a b : ℚ) (h0 : a+b=0) (h1 : x*a+y*b=1) :
    (x-y)*a=1 ∧ -3*(4:ℚ)-4*(-3)=0 ∧ (4:ℚ)-3=1 := by
  rw [show b = -a by linarith] at h1
  exact ⟨by linarith, by norm_num, by norm_num⟩

end ExactOddAsymptotic.HigherDivisibility
