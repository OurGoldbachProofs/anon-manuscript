module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

public import GRHPillars.Decompose
public import GRHPillars.OscTranslate
public import GRHPillars.OscCut

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars.Sharp
noncomputable section
open MeasureTheory Set

/-- A single translation by the line gap suffices to treat every frequency cut. -/
def VariationSpectrum (D V : ℝ) : Prop :=
  ∀ (X : ℝ), 8 ≤ X → ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X →
    ∀ χ : DirichletCharacter ℂ q, ∃ A : ℝ → ℂ,
      Integrable A ∧ (∫ t, ‖A t‖) ≤ 8 * amplitude D X * L X ∧
      (∀ t : ℝ, ‖A t‖ ≤ amplitude D X / (1+|t|)) ∧
      (∀ x ∈ Icc (X/8) (2*X), ‖cumul (charCoeff χ) x - synth (line X) A x‖ ≤ 2 * L X) ∧
      (∫ t : ℝ, ‖A t - A (t+gap X)‖) ≤ V * L X ^ 2

/-- Subtract the translated integral before taking absolute values. On the small
remaining interval the scale itself is bounded, so absolute integration suffices. -/
theorem sharpSpectrum_of_variation {D V : ℝ} (hd : 0 < D) (hv : 0 < V)
    (h : VariationSpectrum D V) : SharpSpectrum := by
  let C := 48 * D + V + 1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C, hc, ?_⟩
  intro X hX q _ hq χ
  obtain ⟨A, hi, hm, ha, hs, hvA⟩ := h X hX q hq χ
  have hD := amp_pos hd hX
  have hC : 48 * amplitude D X ≤ amplitude C X := by
    unfold amplitude
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold C; linarith) (sq_nonneg _)
  refine ⟨A, hi, fun t => (ha t).trans
    (div_le_div_of_nonneg_right (by linarith) (by positivity)), hs, ?_⟩
  intro T hT x hx
  let B := (Icc (-T) T).indicator A
  have hb : Integrable B := hi.indicator measurableSet_Icc
  have hx0 := mem_Ioi.mp (left_pos hX hx)
  have hx1 : 0 ≤ x^(line X) := by positivity
  rw [Me.synth_sub _ hi hb hx0]
  have hn : ‖synth (line X) (A-B) x‖ ≤ 8 * amplitude C X * x^(line X) := by
    by_cases hx' : 2 ≤ x
    · refine (synth_difference hX (hi.sub hb) hx hx').trans
        (mul_le_mul_of_nonneg_right ?_ hx1)
      have hsup (t : ℝ) : ‖A t‖ ≤ amplitude D X :=
        (ha t).trans (div_le_self hD.le (le_add_of_nonneg_right (abs_nonneg _)))
      have hd' : gap X ≤ 1 := (gap_le hX).trans (by norm_num)
      have ht := high_variation hi hsup hD.le hT (gap_pos hX) hd'
      refine (mul_le_mul_of_nonneg_left (ht.trans (add_le_add_left hvA _))
        (show (0 : ℝ) ≤ 48 by norm_num)).trans ?_
      unfold amplitude
      rw [← mul_assoc 2, ← add_mul, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by unfold C; linarith) (sq_nonneg _)
    · have hL : L X ≤ 48 := by
        unfold L
        linarith [Real.log_le_sub_one_of_pos (show 0 < 3*X by linarith), hx.1]
      have hmass : (∫ t, ‖(A-B) t‖) ≤ 8 * amplitude D X * L X := by
        refine (integral_mono (hi.sub hb).norm hi.norm (fun t => ?_)).trans hm
        by_cases ht : t ∈ Icc (-T) T <;> simp [B, ht]
      refine (norm_synth hX hx).trans (mul_le_mul_of_nonneg_right (hmass.trans ?_) hx1)
      linarith only [hC, mul_le_mul_of_nonneg_left hL hD.le]
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (pow_cost hX hx) (sq_nonneg _)).trans_eq ?_
  ring

end
end GRHPillars.Sharp
