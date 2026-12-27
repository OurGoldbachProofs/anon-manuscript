module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmRunPenalty
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

/-- A common budget for blocks of even steps and divisibility by powers of three. -/
theorem algebraic_run_penalty (line : MarkedLineEstimate) {x : ℝ}
    (ha : IsAlgebraic ℚ x) (h : ZNumber x) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ n l : ℕ, (∀ i < l, bit ⌊x⌋₊ (n+i) = 0) →
      l*Real.log (3/2) + ((minpoly ℚ x).natDegree:ℝ) *
        Real.log (Nat.gcd (3^n) (whole 3 2 x n)) < C + δ*n := by
  let D := ((minpoly ℚ x).natDegree:ℝ)
  have hd : 0 < D := by unfold D; exact_mod_cast minpoly.natDegree_pos ha.isIntegral
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let e := δ/(D*Real.log 3)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨C,hC⟩ := line x ha h.1 e he
  refine ⟨C,fun n l hb => ?_⟩
  obtain ⟨hm,heq⟩ := coordinate h n
  have hh := hC n (whole 3 2 x n) hm (by rw [heq]; exact frac_pos h n)
    (by rw [heq]; exact Int.fract_lt_one _)
  rw [heq] at hh
  have hp := log_budget hd he (log_gcd_nonneg n _) hh (run_cost h n l hb)
  rw [show D*Real.log 3*e = δ by unfold e; field_simp] at hp
  exact hp

theorem long_runs_force_transcendence (line : MarkedLineEstimate) {x δ : ℝ}
    (h : ZNumber x) (hδ : 0 < δ)
    (hr : ∀ C : ℝ, ∃ n l : ℕ, (∀ i < l, bit ⌊x⌋₊ (n+i) = 0) ∧ C+δ*n ≤ l*Real.log (3/2)) :
    Transcendental ℚ x := by
  intro ha
  obtain ⟨C,hC⟩ := algebraic_run_penalty line ha h δ hδ
  obtain ⟨n,l,hb,hl⟩ := hr C
  exact (hC n l hb).not_ge (hl.trans (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (log_gcd_nonneg _ _))))

end Iwm
