module

public import GRHApplications.ArcEnergy
public import GRHApplications.FareyLinear
public import GRHApplications.Fourier
public import GRHPillars.SharpPerron

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications
noncomputable section
open Finset GRHPillars ArithmeticFunction

namespace Arc

def mangoldt (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ block N, (vonMangoldt n : ℂ) * phase (n * α)

/-- The model uses the same geometric sum as the grid, even when
the Dirichlet approximant lies outside the principal period. -/
theorem grid_identity (N r b : ℕ) (α : ℝ) (k : ℤ) :
    mangoldt N α - model N r b α =
      gridSum N (6*N) r b (α - (b:ℝ)/r - k) := by
  have h1 (n : ℕ) : phase (n * (α - (b:ℝ)/r - k)) = phase (n * (α - (b:ℝ)/r)) := by
    rw [mul_sub, show (n:ℝ)*k = ((↑n * k : ℤ) : ℝ) by push_cast; rfl, Farey.phase_shift]
  have h2 (n : ℕ) : phase (n * ((b:ℝ)/r)) * phase (n * (α - (b:ℝ)/r)) = phase (n * α) := by
    rw [← phase_plus, ← mul_add, add_sub_cancel]
  rw [mangoldt, model, linearSum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  rw [h1, sub_mul, mul_assoc, h2]

/-- The omitted terms are supported on proper prime powers. -/
theorem powers {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    ‖primeSum N α - mangoldt N α‖ ≤
      Chebyshev.psi (6*N : ℕ) - Chebyshev.theta (6*N : ℕ) := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast,
    primeSum, mangoldt, ← sum_sub_distrib]
  have hs : block N ⊆ Ioc 0 (6*N) := by
    intro n hn
    exact mem_Ioc.mpr ⟨hN.trans (mem_Icc.mp hn).1, (mem_Icc.mp hn).2⟩
  refine (norm_sum_le _ _).trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter (fun n => ¬ n.Prime) hs) (fun _ _ _ => vonMangoldt_nonneg)))
  rw [sum_filter]
  refine sum_le_sum fun n _ => ?_
  by_cases hp : n.Prime
  · simp [hp, vonMangoldt_apply_prime]
  · simp [hp, Ar.norm_phase, abs_of_nonneg vonMangoldt_nonneg]

theorem power_error {N : ℕ} (hN : 16 ≤ N) (α : ℝ) :
    ‖primeSum N α - mangoldt N α‖^2 ≤
      384 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^4 := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : 1 ≤ N := by omega
  have hl := log_scale hn'
  have hQ : (1:ℝ) ≤ Nat.sqrt N := by exact_mod_cast Nat.sqrt_pos.mpr hn'
  have h6 : (1:ℝ) ≤ (↑(6*N : ℕ) : ℝ) := by push_cast; linarith
  have hb := (powers hn' α).trans (Chebyshev.psi_sub_theta_le h6)
  push_cast at hb h6
  have hlo : Real.log (6 * (N:ℝ)) ≤ 2 * Real.log (3 * (N:ℝ)) :=
    (Real.log_le_log (by positivity) (show 6 * (N:ℝ) ≤ 3 * (4*N) by linarith)).trans
      (log_bound hN)
  calc
    _ ≤ (2 * Real.sqrt (6 * N) * Real.log (6 * N))^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb _
    _ = 24 * (N:ℝ) * Real.log (6 * N)^2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    _ ≤ 24 * (4 * (Nat.sqrt N : ℝ)^2) * (2 * Real.log (3 * (N:ℝ)))^2 := by
      have hs := scale hn'
      have hp := Real.log_nonneg h6
      gcongr
    _ = 384 * (Nat.sqrt N : ℝ)^2 * Real.log (3 * (N:ℝ))^2 := by ring
    _ ≤ _ := by gcongr <;> norm_num

end Arc

/-- Uniform approximation on every Dirichlet arc with denominator at most
twice the square-root cutoff. The squared error costs four logarithms. -/
theorem arc_estimate (hg : PrimitiveGRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 16 ≤ N → ∀ (α : ℝ) (r b : ℕ) (k : ℤ),
      1 ≤ r → r ≤ 2 * Nat.sqrt N → b ∈ residues r →
      |α - (b:ℝ)/r - k| ≤ 1 / (2 * (Nat.sqrt N : ℝ) * r) →
      ‖primeSum N α - model N r b α‖^2 ≤
        D * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^4 := by
  obtain ⟨C, hC, g⟩ := grid_four hg
  refine ⟨16384 * C + 768, by positivity, ?_⟩
  intro N hN α r b k hr hu hb hβ
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hG := Arc.gridded hN hC (g (4 * N) (by linarith)) hr hu
    (mem_range.mp (mem_filter.mp hb).1) hβ
  rw [← Arc.grid_identity] at hG
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le_norm_sub_add_norm_sub _ (Arc.mangoldt N α) _) 2).trans ?_
  nlinarith only [hG, Arc.power_error hN α, sq_nonneg
    (‖primeSum N α - Arc.mangoldt N α‖ - ‖Arc.mangoldt N α - model N r b α‖)]

end
end GRHApplications
