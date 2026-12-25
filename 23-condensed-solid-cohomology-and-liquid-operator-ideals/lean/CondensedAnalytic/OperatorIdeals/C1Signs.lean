import Mathlib

/-! A simultaneous first-moment lower bound obtained by choosing signs
with a quartic potential. No probability spaces or nonemptiness assumptions. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.C1
open Finset
variable {I J : Type}

def envelope (V x r : ℝ) :=
  (6*V*(x^2+r)-(x^4+6*x^2*r+3*r^2))/(12*(Real.sqrt V)^3)

lemma envelope_step (V x r a : ℝ) :
    2 * envelope V x (a^2+r) ≤ envelope V (x+a) r + envelope V (x-a) r := by
  unfold envelope
  rw [← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [show 0 ≤ a^4 by positivity]

lemma envelope_initial {V : ℝ} (hV : 0 ≤ V) :
    envelope V 0 V = Real.sqrt V/4 := by
  rcases hV.eq_or_lt with h|h
  · simp [envelope,← h]
  unfold envelope
  have h' := Real.sqrt_pos.mpr h
  field_simp
  rw [show Real.sqrt V ^ 4 = V^2 by rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt hV]]
  ring

lemma envelope_last {V : ℝ} (hV : 0 ≤ V) (x : ℝ) : envelope V x 0 ≤ |x| := by
  rcases hV.eq_or_lt with h|h
  · simp [envelope,← h]
  unfold envelope
  rw [div_le_iff₀ (by positivity)]
  have hw := Real.sq_sqrt hV
  have hnn := Real.sqrt_nonneg V
  generalize Real.sqrt V = w at *
  rw [← hw,← sq_abs x,show x^4 = |x|^4 by rw [Even.pow_abs (by decide : Even 4)]]
  have h₁ : 0 ≤ (|x|-w)^2 * (|x|+2*w) * |x| := by positivity
  have h₂ : 0 ≤ (|x|-2*w)^2 * (|x|+4*w) * |x| := by positivity
  linarith only [h₁,h₂,mul_nonneg (abs_nonneg x) (pow_nonneg hnn 3)]

lemma choose_signs (s : Finset I) (t : Finset J) (C : I → J → ℝ) (V X : J → ℝ) :
    ∃ e : I → ℝ, (∀ i, |e i| = 1) ∧
    ∑ j ∈ t, envelope (V j) (X j) (∑ i ∈ s, (C i j)^2) ≤
      ∑ j ∈ t, envelope (V j) (X j + ∑ i ∈ s, e i*C i j) 0 := by
  classical
  induction s using Finset.induction_on generalizing X with
  | empty => exact ⟨fun _ => 1,fun _ => abs_one,by simp⟩
  | @insert i s hi ih =>
    let P (z : ℝ) := ∑ j ∈ t, envelope (V j) (X j + z*C i j) (∑ l ∈ s, (C l j)^2)
    let W := ∑ j ∈ t, envelope (V j) (X j) (∑ l ∈ insert i s, (C l j)^2)
    have hs : 2*W ≤ P 1 + P (-1) := by
      unfold W P
      rw [mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro j _
      rw [sum_insert hi,one_mul,neg_one_mul,← sub_eq_add_neg]
      exact envelope_step ..
    have he : ∃ z : ℝ, |z| = 1 ∧ W ≤ P z := by
      rcases le_total (P 1) (P (-1)) with h|h
      · exact ⟨-1,by norm_num,by linarith⟩
      exact ⟨1,abs_one,by linarith⟩
    obtain ⟨z,hz,hw⟩ := he
    obtain ⟨e,he,hp⟩ := ih (fun j => X j + z*C i j)
    refine ⟨Function.update e i z,fun j => ?_,hw.trans (hp.trans_eq ?_)⟩
    · by_cases h : j = i <;> simp [h,hz,he]
    apply sum_congr rfl
    intro j _
    rw [sum_insert hi,Function.update_self,add_assoc]
    congr 3
    exact sum_congr rfl fun l hl => by
      rw [Function.update_of_ne (by rintro rfl; contradiction : l ≠ i)]

theorem simultaneous (s : Finset I) (t : Finset J) (C : I → J → ℝ) :
    ∃ e : I → ℝ, (∀ i, |e i| = 1) ∧
    ∑ j ∈ t, Real.sqrt (∑ i ∈ s, (C i j)^2) / 4 ≤
      ∑ j ∈ t, |∑ i ∈ s, e i*C i j| := by
  let V (j) := ∑ i ∈ s, (C i j)^2
  have hV (j) : 0 ≤ V j := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨e,he,h⟩ := choose_signs s t C V (fun _ => 0)
  refine ⟨e,he,le_trans (le_of_eq ?_) (h.trans ?_)⟩
  · exact sum_congr rfl fun j _ => (envelope_initial (hV j)).symm
  exact sum_le_sum fun j _ => by rw [zero_add]; exact envelope_last (hV j) _

end CondensedAnalytic.OperatorIdeals.C1
