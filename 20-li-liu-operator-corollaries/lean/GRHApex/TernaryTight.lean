module

/- Adapts GRHDeepExt.GoldbachTernary (Apache-2.0)
   to a single dyadic block. Subtracting a prime up to 2B from a target near
   8B avoids the loss from adding exceptional counts down to small scales. -/
public import GRHApex.TernaryArc

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex
noncomputable section
open GRHPillars GRHApplications Finset
open scoped Classical

namespace Ternary

theorem log_envelope (x : ℝ) (hx : 10^58 ≤ x) :
    Real.log (3*x) ≤ 138 * (x/10^58)^(1/16:ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h10 : Real.log 10 ≤ (7:ℝ)/3 := by
    have ha := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)
    rw [show (10:ℝ) = (5/4)*2^3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast
    linarith only [ha, Real.log_two_lt_d9]
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  have h1 : 1 ≤ x/10^58 := (one_le_div (by positivity)).mpr hx
  have ha := Real.one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 1/16)
  have hb := Real.log_le_sub_one_of_pos (by positivity : 0 < (x/10^58)^(1/16:ℝ))
  rw [Real.log_rpow (by positivity), Real.log_div hx0.ne' (by positivity), Real.log_pow] at hb
  rw [Real.log_mul (by norm_num) hx0.ne']
  push_cast at hb
  linarith only [h3, h10, ha, hb]

theorem log_margin (x : ℝ) (hx : 10^58 ≤ x) :
    (85 * 10^10 + 1) * Real.log (3*x)^8 ≤ 6/5 * Real.sqrt x := by
  have h1 : 1 ≤ x := le_trans (by norm_num) hx
  have hl := Real.log_nonneg (by linarith : 1 ≤ 3*x)
  have hs : Real.sqrt (10^58) = 10^29 := by
    rw [show (58:ℕ) = 29*2 by rfl, pow_mul, Real.sqrt_sq (by positivity)]
  calc
    _ ≤ (85 * 10^10 + 1) * (138 * (x/10^58)^(1/16:ℝ))^8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl (log_envelope x hx) _) (by positivity)
    _ = ((85 * 10^10 + 1) * 138^8 / 10^29) * Real.sqrt x := by
      rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ x/10^58)]
      rw [show (1/16)*(↑(8:ℕ):ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_div (by linarith), hs]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

theorem margin (N : ℕ) (hN : 10^58 ≤ N) :
    85 * 10^10 * Real.sqrt N * Real.log (3 * (N:ℝ))^7 + 1 < (Nat.primeCounting (2*N) : ℝ) := by
  have hlog := log_margin N (by exact_mod_cast hN)
  have h8 : 8 ≤ N := le_trans (by norm_num) hN
  clear hN
  have hx : (8:ℝ) ≤ N := by exact_mod_cast h8
  have h3 := log_scale (show 1 ≤ N by omega)
  have hs : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by linarith)
  have hb : 1 ≤ Real.sqrt N * Real.log (3 * (N:ℝ)) ^ 7 :=
    one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ h3)
  refine lt_of_lt_of_le ?_ (Chebyshev.pi_ge_of_four_le (show 4 ≤ 2*N by omega))
  push_cast
  have hp : 0 < Real.log (2 * (N:ℝ)) := Real.log_pos (by linarith)
  have hu : Real.log (2 * (N:ℝ)) ≤ Real.log (3 * (N:ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [lt_div_iff₀ hp]
  calc
    _ ≤ ((85 * 10^10 + 1) * Real.sqrt N * Real.log (3 * (N:ℝ)) ^ 7) * Real.log (3 * (N:ℝ)) :=
      mul_le_mul (by linarith only [hb]) hu hp.le (by positivity)
    _ = ((85 * 10^10 + 1) * Real.log (3 * (N:ℝ)) ^ 8) * Real.sqrt N := by ring
    _ ≤ 6/5 * Real.sqrt N * Real.sqrt N := mul_le_mul_of_nonneg_right hlog (Real.sqrt_nonneg _)
    _ = 6/5 * (N:ℝ) := by rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
    _ < _ := by
      linarith only [hx,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) N)]

theorem block_injection {M N : ℕ} (hM : 7 ≤ M) (hlo : 8*M ≤ N+7) (hhi : N ≤ 8*M) (ho : Odd N)
    (h : ¬ ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ N = p₁ + p₂ + p₃) :
    Nat.primeCounting (2*M) ≤ (exceptions (6*M-7) (8*M)).card + 1 := by
  have h2 : 2 ∈ Nat.primesLE (2*M) := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  rw [← Nat.primesLE_card_eq_primeCounting, ← card_erase_add_one h2]
  refine Nat.add_le_add_right (card_le_card_of_injOn (fun p => N-p) ?_ ?_) 1
  · intro p hp
    obtain ⟨hne, hp'⟩ := mem_erase.mp hp
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp'
    change N-p ∈ exceptions (6*M-7) (8*M)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      Nat.Odd.sub_odd ho (hpr.odd_of_ne_two hne), ?_⟩
    rintro ⟨r, s, hr, hs, he⟩
    exact h ⟨r, s, p, hr, hs, hpr, by omega⟩
  · intro p hp r hr hpr
    have hp' := (Nat.mem_primesLE.mp (mem_erase.mp hp).2).1
    have hr' := (Nat.mem_primesLE.mp (mem_erase.mp hr).2).1
    dsimp only at hpr
    omega

end Ternary

/-- A single interval of binary exceptions suffices for each odd target. -/
theorem ternary_goldbach_explicit (hg : PrimitiveGRH) (N : ℕ) (hN : 8*10^58 ≤ N) (ho : Odd N) :
    ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ N = p₁ + p₂ + p₃ := by
  let M := (N + 7) / 8
  have hM : 10^58 ≤ M := by unfold M; omega
  have hM7 : 7 ≤ M := le_trans (by norm_num) hM
  by_contra hbad
  have hu : (Nat.primeCounting (2*M) : ℝ) ≤ ((exceptions (6*M-7) (8*M)).card : ℝ) + 1 :=
    by
      exact_mod_cast Ternary.block_injection (N := N) hM7
        (by unfold M; omega) (by unfold M; omega) ho hbad
  exact (Ternary.margin M hM).not_ge
    (hu.trans (add_le_add_left (Ternary.exceptional_block hg M (le_trans (by norm_num) hM)) 1))

end
end GRHApex
