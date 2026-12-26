module

public import GRHCanon.FiniteFourier
public import GRHCanon.SmoothHarmonic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHCanon.MV
noncomputable section
open Finset GRHPillars GRHPillars.Ar GRHApplications
variable {N Y q : ℕ} {B α : ℝ}

/-- Summation by parts on the sequence supported on primes. -/
theorem abel (f w : ℕ → ℂ) (hk : Y ≤ N) :
    (∑ p ∈ N.primesLE, f p * w p) - ∑ p ∈ Y.primesLE, f p * w p =
      (∑ p ∈ N.primesLE, f p) * w N - (∑ p ∈ Y.primesLE, f p) * w Y +
      ∑ n ∈ Ico Y N, (∑ p ∈ n.primesLE, f p) * (w n - w (n+1)) := by
  induction N, hk using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, Nat.primesLE_succ]
    split
    · have hh : n+1 ∉ Nat.primesLE n := by simp [Nat.mem_primesLE]
      rw [sum_insert hh,sum_insert hh,add_sub_assoc,ih]
      ring
    · rw [ih]
      ring

theorem phase_step (t : ℝ) (n : ℕ) :
    ‖phase (n * t) - phase (↑(n+1:ℕ) * t)‖ ≤ 16 * |t| := by
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,phase_plus,← mul_one (phase ((n:ℝ)*t)),
    mul_assoc,one_mul,← mul_sub,norm_mul,norm_phase,one_mul,norm_sub_rev]
  by_cases h : ‖arg t‖ ≤ 1
  · refine (Complex.norm_exp_sub_one_le h).trans ?_
    rw [arg_norm]
    linarith only [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg t)]
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_phase,norm_one]
    rw [arg_norm] at h
    linarith only [h,mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg t)]

theorem perturb (f : ℕ → ℂ) (t : ℝ) (hB : 0 ≤ B)
    (h : ∀ m ≤ N, ‖∑ p ∈ Nat.primesLE m, f p‖ ≤ B) :
    ‖∑ p ∈ N.primesLE, f p * phase (p * t)‖ ≤ B * (1 + 16 * N * |t|) := by
  have he := abel f (fun n => phase (n*t)) (Nat.zero_le N)
  simp only [Nat.primesLE_zero, sum_empty, zero_mul, sub_zero] at he
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_phase,mul_one]
  refine (add_le_add (h N le_rfl) ((norm_sum_le _ _).trans
    (sum_le_card_nsmul _ _ (B * (16 * |t|)) ?_))).trans_eq ?_
  · intro n hn
    rw [norm_mul]
    exact mul_le_mul (h n (mem_Ico.mp hn).2.le) (phase_step _ _) (norm_nonneg _) hB
  · simp only [Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
    ring

theorem abel_reciprocal (f : ℕ → ℂ) (hY : 1 ≤ Y) (hk : Y ≤ N) (hn : N ≤ q)
    (hB : 0 ≤ B) (hp : ∀ m ∈ Icc Y N, ‖∑ p ∈ Nat.primesLE m, f p‖ ≤ B * m) :
    ‖(∑ p ∈ N.primesLE, f p / p) - (∑ p ∈ Y.primesLE, f p / p)‖ ≤
      4 * B * Real.log (3 * q) := by
  have he (n : ℕ) (h : n ∈ Icc Y N) : ‖(∑ p ∈ n.primesLE, f p) * (n:ℂ)⁻¹‖ ≤ B := by
    have h0 : 0 < n := hY.trans (mem_Icc.mp h).1
    rw [norm_mul,norm_inv,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_right (hp n h) (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans_eq
      (by field_simp)
  simp_rw [div_eq_mul_inv]
  rw [abel f (fun p => (p:ℂ)⁻¹) hk]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add (he N (mem_Icc.mpr ⟨hk,le_rfl⟩))
      (he Y (mem_Icc.mpr ⟨le_rfl,hk⟩)))) ((norm_sum_le _ _).trans (show _ ≤ B * (2 * Real.log (3 * q)) from ?_))).trans ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_block_bound (hY.trans hk) hn) hB)
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show Ico Y N ⊆ Icc 1 N from fun n h => mem_Icc.mpr
        ⟨hY.trans (mem_Ico.mp h).1,(mem_Ico.mp h).2.le⟩) (fun _ _ _ => by positivity))
    refine sum_le_sum fun n h => ?_
    obtain ⟨hl,hu⟩ := mem_Ico.mp h
    have h0 : 0 < n := hY.trans hl
    have h1 : (0:ℝ) < n := by positivity
    have hc : (n:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    have hc' : (n:ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    rw [norm_mul, show (n:ℂ)⁻¹ - (↑(n+1:ℕ):ℂ)⁻¹ = ((n:ℂ)*↑(n+1:ℕ))⁻¹ by
      push_cast; field_simp; ring, norm_inv,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_right (hp n (mem_Icc.mpr ⟨hl,hu.le⟩)) (by positivity)).trans ?_
    push_cast
    field_simp
    linarith
  · linarith only [mul_le_mul_of_nonneg_left (log_scale ((hY.trans hk).trans hn)) hB]

end
end GRHCanon.MV
