import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace PowerSumCert

noncomputable def term (t : ℝ) (k : ℕ) : ℝ :=
  2 * (1 / (2 * (k : ℝ) + 1)) * t ^ (2 * k + 1)

/-- Both endpoints of the Taylor certificate. Take n = 80 for odd powers through 159. -/
theorem ln_bounds (x : ℝ) (hx : 1 ≤ x) (n : ℕ) :
    let t := (x - 1) / (x + 1)
    let s := ∑ k ∈ Finset.range n, term t k
    s ≤ Real.log x ∧ Real.log x ≤ s + 2 / (2 * (n : ℝ) + 1) *
      t ^ (2 * n + 1) / (1 - t * t) := by
  let t := (x - 1) / (x + 1)
  have hp : 0 < x + 1 := by linarith
  have h0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) hp.le
  have h1 : t < 1 := (div_lt_one hp).mpr (by linarith)
  have hs : HasSum (term t) (Real.log x) := by
    have h := Real.hasSum_log_one_add (sub_nonneg.mpr hx)
    rw [show 1 + (x - 1) = x by ring, show x - 1 + 2 = x + 1 by ring] at h
    exact h
  have ht := (hasSum_nat_add_iff' n).mpr hs
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg t)
    (show t ^ 2 < 1 by nlinarith only [h0, h1])).mul_left
      (2 / (2 * (n : ℝ) + 1) * t ^ (2 * n + 1))
  refine ⟨sub_nonneg.mp (ht.nonneg fun j => by unfold term; positivity), ?_⟩
  have hu := hasSum_le (f := fun j => term t (j + n)) (fun j => ?_) ht hg
  · rw [div_eq_mul_inv _ (1 - t * t), ← sq]
    exact sub_le_iff_le_add'.mp hu
  · unfold term
    rw [show 2 * (j + n) + 1 = 2 * n + 1 + 2 * j by omega, pow_add, pow_mul,
      ← mul_assoc, ← mul_div_assoc, mul_one]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    push_cast
    linarith

def G : ℚ := 10729 / 100000
def g : ℚ := 10009 / 100000
def T : ℚ := 1162675 / 10000000
def b : ℚ := 12199 / 100000
def c : ℚ := 5112 / 100000
def b' : ℚ := b + 3 / 7 * (29349 / 200000 - b)

/-- The low-order corrections and strict slope margins of both covers. -/
theorem height_caps :
    G + 1 / 6 < 3 / 8 ∧ 2 * G + 1 / 12 - T < 1 / 4 ∧
    3 * (G - g) < 1 / 8 ∧ 1 / 12 < g ∧ g < G ∧ G < T ∧
    b' > b ∧ b' + c > 1 / 6 ∧ c + 5 / 26 < 257 / 1000 ∧
    2 * c < 257 / 1000 ∧ (10 : ℚ) / 39 < 257 / 1000 ∧
    3 * (c - 4202 / 100000) < 257 / 1000 ∧ c < 107545 / 200000 ∧
    c < b' ∧ (306 : ℚ) / 1000 < 4 / 13 ∧ (306 : ℚ) / 1000 < 3065 / 10000 := by
  norm_num [G, g, T, b', b, c]

theorem high_rates (j : ℚ) (hj : 7 ≤ j) :
    j * b' ≤ 4 * b + (j - 4) * (29349 / 200000) ∧
    j * c ≤ 4 * c + (j - 4) * (107545 / 200000) ∧
    j * G ≤ 4 * G + (j - 4) * T := by
  unfold b' b c G T
  constructor
  · linarith
  constructor <;> linarith

/-- Turn any strictly positive certified rate and an outward bound on the
right hand side into a binary cut. No assertion of a spectral inequality. -/
theorem cap_of_rate {M : ℕ} (hM : 0 < M) (L : ℕ) {rate bound lo : ℚ}
    (hr : 0 < rate) (hl : (lo : ℝ) ≤ Real.log 2)
    (h : (rate : ℝ) * Real.log M < bound)
    (hc : bound ≤ rate * (L * lo)) : M < 2 ^ L := by
  have hr' : (0 : ℝ) < rate := by exact_mod_cast hr
  have hc' : (bound : ℝ) ≤ rate * ((L : ℝ) * lo) := by exact_mod_cast hc
  have hlog : Real.log M < Real.log ((2 : ℝ) ^ L) := by
    rw [Real.log_pow]
    exact lt_of_lt_of_le ((mul_lt_mul_iff_right₀ hr').mp (h.trans_le hc'))
      (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg L))
  have h' := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog
  exact_mod_cast h'

#print axioms ln_bounds
#print axioms height_caps
#print axioms high_rates
#print axioms cap_of_rate
end PowerSumCert
