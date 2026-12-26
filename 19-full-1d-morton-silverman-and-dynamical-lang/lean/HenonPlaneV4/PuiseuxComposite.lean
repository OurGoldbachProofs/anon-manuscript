import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace PuiseuxGaps

/-- Count all strictly contracting steps irrespective of which prime drops. -/
def contractions (d : ℕ) (k : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => contractions d k n + if k n < d then 1 else 0

theorem telescope {d : ℕ} (hd : 2 ≤ d) {k : ℕ → ℕ} {x : ℕ → ℚ}
    (n : ℕ) (pos : ∀ i, i ≤ n → 0 ≤ x i)
    (h : ∀ i, i < n → k i ≤ d ∧ (d:ℚ) * x (i+1) ≤ k i * x i) :
    (d:ℚ)^contractions d k n * x n ≤ ((d:ℚ)-1)^contractions d k n * x 0 := by
  have hd' : (2:ℚ) ≤ d := by exact_mod_cast hd
  induction n with
  | zero => simp [contractions]
  | succ n ih =>
    have hi := ih (fun i hl => pos i (by omega)) (fun i hl => h i (by omega))
    have hx := pos n (by omega)
    obtain ⟨hk,hr⟩ := h n (by omega)
    rw [contractions]
    split
    next hl =>
      have ht : (k n:ℚ)+1 ≤ d := by exact_mod_cast hl
      have hu : (d:ℚ)*x (n+1) ≤ (d-1:ℚ)*x n :=
        hr.trans (mul_le_mul_of_nonneg_right (by linarith) hx)
      rw [pow_succ, pow_succ]
      calc
        _ = (d:ℚ)^contractions d k n * (d * x (n+1)) := mul_assoc _ _ _
        _ ≤ (d:ℚ)^contractions d k n * ((d-1:ℚ) * x n) :=
          mul_le_mul_of_nonneg_left hu (by positivity)
        _ = ((d:ℚ)-1) * ((d:ℚ)^contractions d k n * x n) := by ring
        _ ≤ ((d:ℚ)-1) * (((d:ℚ)-1)^contractions d k n * x 0) :=
          mul_le_mul_of_nonneg_left hi (by linarith)
        _ = _ := by ring
    next hl =>
      rw [show k n = d by omega] at hr
      exact le_trans (mul_le_mul_of_nonneg_left
        (le_of_mul_le_mul_left hr (by linarith : (0:ℚ) < d)) (by positivity)) hi

theorem gapBound {d : ℕ} (hd : 2 ≤ d) {k : ℕ → ℕ} {x : ℕ → ℚ}
    {n : ℕ} (pos : ∀ i, i ≤ n → 0 ≤ x i)
    (h : ∀ i, i < n → k i ≤ d ∧ (d:ℚ) * x (i+1) ≤ k i * x i)
    {M Q : ℚ} (hm : 0 < M) (first : x 0 ≤ Q) (last : 1 ≤ M * x n) :
    (d:ℚ)^contractions d k n ≤ M * Q * ((d:ℚ)-1)^contractions d k n := by
  have hd' : 0 ≤ (d:ℚ)-1 := by
    have : (2:ℚ) ≤ d := by exact_mod_cast hd
    linarith
  let t := contractions d k n
  calc
    _ = (d:ℚ)^t * 1 := by rw [mul_one]
    _ ≤ (d:ℚ)^t * (M * x n) := mul_le_mul_of_nonneg_left last (by positivity)
    _ = M * ((d:ℚ)^t * x n) := by ring
    _ ≤ M * (((d:ℚ)-1)^t * Q) := mul_le_mul_of_nonneg_left
      ((telescope hd n pos h).trans (mul_le_mul_of_nonneg_left first (by positivity))) hm.le
    _ = _ := by ring

/-- For the primes away from the degree, each move past a grid point
costs a definite amount, even with no bound on the return time. -/
theorem gridLoss {a q r d k c : ℚ}
    (hk : k + 1 ≤ d) (ha : 1 ≤ c*(q-a)) (hr : d*r = (d-k)*a + k*q) :
    1 ≤ d*c*(q-r) := by
  have h := mul_le_mul_of_nonneg_left ha (show 0 ≤ d-k by linarith)
  linarith only [hk, h, congrArg (fun t => c*t) hr]

theorem gridStay {q r a d k : ℚ} (hk : 0 < k) (hd : k ≤ d)
    (hq : a < q) (hr : d*r = (d-k)*a + k*q) : a < r ∧ r ≤ q := by
  have h := mul_pos hk (sub_pos.mpr hq)
  have h' := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hq.le)
  have hp := hk.trans_le hd
  constructor
  · exact lt_of_mul_lt_mul_left (by linarith : d*a < d*r) hp.le
  · exact le_of_mul_le_mul_left (by linarith : d*r ≤ d*q) hp

theorem lastSexticSteps (i j l b c : ℕ) (hi : i < 4) (ho : i % 2 = 1)
    (hj : j < 8) (hl : l < 16) (hb : b ≤ 1) (hc : c ≤ 1)
    (x : 3*i = j+2*b) (y : 3*j = l+4*c) (v : 4*b < j) (w : 8*c < l) :
    i = 1 ∧ j = 3 ∧ l = 9 ∧ b = 0 ∧ c = 0 := by
  have : i = 1 ∨ i = 3 := by omega
  rcases this with rfl | rfl <;> omega

#print axioms telescope
#print axioms gapBound
#print axioms gridLoss
#print axioms gridStay
#print axioms lastSexticSteps
end PuiseuxGaps
