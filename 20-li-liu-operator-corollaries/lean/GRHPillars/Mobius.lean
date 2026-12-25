module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

public import GRHPillars.Littlewood
public import GRHPillars.Mertens
public import GRHPillars.MuTail

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open Complex Filter MeasureTheory Set Metric
open scoped Topology Classical

theorem reciprocal_eq {s : ℂ} (hs : s ≠ 1) : reciprocal s = (riemannZeta s)⁻¹ := by
  rw [reciprocal,DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
    DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq,
    ← div_div, div_self (sub_ne_zero.mpr hs), one_div]

theorem reciprocal_at_pole : reciprocal 1 = 0 := by simp [reciprocal]

/-- Absolute convergence takes care of the exterior of the strip. -/
theorem reciprocal_right :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, 2 ≤ s.re → ‖reciprocal s‖ ≤ B := by
  let a : ℕ → ℂ := fun n => ArithmeticFunction.moebius n
  have h₂ : Summable (LSeries.term a 2) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by norm_num)
  refine ⟨1 + ∑' n, ‖LSeries.term a 2 n‖,
    add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg fun _ => norm_nonneg _), ?_⟩
  intro s hs
  have h : 1 < s.re := by linarith
  have hi : Summable (LSeries.term a s) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr h
  rw [← Mertens.series_eq h]
  refine (norm_tsum_le_tsum_norm hi.norm).trans
    ((hi.norm.tsum_le_tsum ?_ h₂.norm).trans (le_add_of_nonneg_left zero_le_one))
  intro n
  rw [LSeries.norm_term_eq,LSeries.norm_term_eq]
  split
  · exact le_rfl
  · rename_i hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact div_le_div₀ (norm_nonneg _) le_rfl (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hn' (by simpa using hs))

theorem reciprocal_growth (hg : PrimitiveGRH) (δ ε : ℝ) (hδ : 0 < δ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1/2 + δ ≤ s.re →
      ‖reciprocal s‖ ≤ C * (2 + |s.im|)^ε := by
  let c := min (1/2 + δ) (3/4)
  obtain ⟨A,ha,hu⟩ := littlewood hg c ε (lt_min (by linarith) (by norm_num))
    (min_le_right _ _) he
  obtain ⟨B,hb,hb'⟩ := reciprocal_right
  refine ⟨max A B,lt_max_of_lt_left ha,?_⟩
  intro s hs
  rcases le_total s.re 2 with h|h
  · exact (hu s ((min_le_left _ _).trans hs) h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (hb' s h).trans ((le_max_right A B).trans
      (le_mul_of_one_le_right (le_trans ha.le (le_max_left _ _))
        (Real.one_le_rpow (by linarith [abs_nonneg s.im]) he.le)))

theorem inv_zeta_growth (hg : PrimitiveGRH) (δ ε : ℝ) (hδ : 0 < δ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1/2 + δ ≤ s.re → s ≠ 1 →
      ‖(riemannZeta s)⁻¹‖ ≤ C * (2 + |s.im|)^ε := by
  obtain ⟨C,hC,h⟩ := reciprocal_growth hg δ ε hδ he
  exact ⟨C,hC,fun s hs hs' => by rw [← reciprocal_eq hs']; exact h s hs⟩

theorem mertens (hg : PrimitiveGRH) : MertensBound :=
  mertens_of_littlewood hg (littlewood hg)

theorem mertens_sigma (hg : PrimitiveGRH) (σ : ℝ) (hσ : σ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      |∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤ C * (X : ℝ)^(1-σ) := by
  simpa only [show (1:ℝ)/2+(1/2-σ) = 1-σ by ring] using mertens hg (1/2-σ) (by linarith)

theorem moment_tail (hg : PrimitiveGRH) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ MomentBound C σ :=
  (mertens hg).momentBound σ hσ hσ'

theorem conditional_convergence (hg : PrimitiveGRH) (j : ℕ) (hj : j ≤ 1) :
    (∃ s : ℝ, Tendsto (fun K : ℕ => ∑ n ∈ Finset.Icc 1 K, muMoment j n) atTop (𝓝 s)) ∧
      ¬ Summable (fun n : ℕ => muMoment j (1+n)) := by
  obtain ⟨_,_,h⟩ := moment_tail hg (1/3) (by norm_num) (by norm_num)
  exact h.conditional j hj

end
end GRHPillars
