module

public import FunctionFieldBSDBrauerSiegel.WeilFejer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section
namespace FunctionFieldBSDBrauerSiegel

open Finset

variable {d : ℕ}

def endpointSquare (m : ℕ) (t : ℝ) (z : ℂ) : ℝ :=
  ‖(∑ j ∈ range m, z^j) * z + t‖^2

def crossMoment (m : ℕ) (f : ℕ → ℝ) := ∑ j ∈ range m, f (j+1)

theorem endpointIdentity (m : ℕ) (t : ℝ) {z : ℂ} (h : ‖z‖ = 1) :
    endpointSquare m t z = m + t^2 + 2 * triangle m (fun k => (z^k).re) +
      2*t * crossMoment m (fun k => (z^k).re) := by
  have e : ((∑ j ∈ range m, z^j)*z).re = crossMoment m (fun k => (z^k).re) := by
    rw [sum_mul, Complex.re_sum]
    simp only [crossMoment, pow_succ]
  unfold endpointSquare
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq, norm_mul, h,
    mul_one, Complex.normSq_ofReal, Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, e]
  have hf := fejerIdentity m h
  unfold fejerSquare at hf
  rw [hf]
  ring

theorem endpointRank (S : Spectrum d) (m : ℕ) (t : ℝ) :
    (central S : ℝ) * (m+t)^2 ≤
      d * (m+t^2) + 2 * triangle m (moment S) + 2*t * crossMoment m (moment S) := by
  calc
    _ = ∑ i, (if S.z i = 1 then (1 : ℝ) else 0) * (m+t)^2 := by
      rw [← sum_mul, centralSum]
    _ ≤ ∑ i, endpointSquare m t (S.z i) := by
      apply sum_le_sum
      intro i _
      split
      · rw [‹S.z i = 1›]
        simp [endpointSquare, ← Complex.ofReal_natCast, ← Complex.ofReal_add]
      · rw [zero_mul]
        exact sq_nonneg _
    _ = _ := by
      have ec : (∑ i, crossMoment m (fun k => (S.z i ^ k).re)) =
          crossMoment m (moment S) := by
        unfold crossMoment moment
        rw [sum_comm]
      simp_rw [fun i => endpointIdentity m t (S.unit i)]
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ec, triangleSum]
      simp [mul_add]

theorem endpointBudget (S : Spectrum d) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (F : ℕ → ℝ)
    (hF : ∀ k, 0 < k → k ≤ m → moment S k ≤ F k) :
    (central S : ℝ) * (m+t)^2 ≤
      d * (m+t^2) + 2 * triangle m F + 2*t * crossMoment m F := by
  refine (endpointRank S m t).trans ?_
  have ht' := triangleMonotone m (fun k hk h => hF k hk h.le)
  have hc : crossMoment m (moment S) ≤ crossMoment m F :=
    sum_le_sum fun j hj => hF _ (Nat.succ_pos j) (mem_range.mp hj)
  gcongr

/-- The stationary point is a global minimum whenever it is admissible. -/
theorem endpointOptimum {m A B D t u : ℝ}
    (h : (m*D-B)*t = A-m*B) (hD : 0 ≤ m*D-B) (ht : 0 < m+t) (hu : 0 < m+u) :
    (A+2*B*t+D*t^2)/(m+t)^2 ≤ (A+2*B*u+D*u^2)/(m+u)^2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have p := mul_nonneg (mul_nonneg hD ht.le) (sq_nonneg (u-t))
  have e : A = (m*D-B)*t + m*B := by linarith
  rw [e]
  linarith only [p]

#print axioms endpointIdentity
#print axioms endpointRank
#print axioms endpointBudget
#print axioms endpointOptimum

end FunctionFieldBSDBrauerSiegel
