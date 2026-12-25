import CondensedAnalytic.OperatorIdeals.C1Signs
import CondensedAnalytic.OperatorIdeals.C1Fits

/-! A group of rows spends one direction. The remaining cost is measured
using prescribed nonnegative column weights. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.C1
open CondensedAnalytic.LiquidTheory.Price Finset
variable {I J : Type} {u : I → ℝ} {s : Finset I}

lemma rounding_cost {x a e : ℝ} (hx : |x| ≤ a) (he : |e| = 1) :
    |x-e*a| = a-e*x := by
  rcases eq_or_eq_neg_of_abs_eq he with h|h
  · rw [h,one_mul,one_mul,abs_of_nonpos (sub_nonpos.mpr (le_abs_self x |>.trans hx))]
    ring
  rw [h,neg_one_mul,neg_one_mul,abs_of_nonneg (by linarith only [(abs_le.mp hx).1] :
    0 ≤ x - -a)]
  ring

lemma choose_column (s : Finset I) (x e : I → ℝ) (hx : ∀ i ∈ s, |x i| ≤ u i)
    (he : ∀ i, |e i| = 1) :
    ∃ d : ℝ, |d| ≤ 1 ∧
      2 * (∑ i ∈ s, |x i-d*(e i*u i)|) ≤
        (∑ i ∈ s, |x i|) + mass u s - |∑ i ∈ s, e i*x i| := by
  let S := ∑ i ∈ s, e i*x i
  obtain ⟨d,hd,hS⟩ : ∃ d : ℝ, |d| = 1 ∧ d*S = |S| := by
    rcases le_total 0 S with h|h
    · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg h]⟩
    exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos h]⟩
  have hw : (∑ i ∈ s, |x i-d*(e i*u i)|) = mass u s - |S| := by
    rw [← hS]
    unfold S mass
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_assoc,← mul_assoc]
    exact rounding_cost (hx i hi) (by rw [abs_mul,hd,he,one_mul])
  rcases le_total (∑ i ∈ s, |x i|) (mass u s - |S|) with h|h
  · refine ⟨0,by norm_num,?_⟩
    simp only [zero_mul,sub_zero]
    change _ ≤ _ + _ - |S|
    linarith
  refine ⟨d,hd.le,?_⟩
  change _ ≤ _ + _ - |S|
  linarith

lemma batch_cs (hs : s.card = batch) (x : I → ℝ) :
    (∑ i ∈ s, |x i|) ≤ (10:ℝ)^15 * Real.sqrt (∑ i ∈ s, (x i)^2) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => |x i|)
  simp only [sq_abs,hs] at h
  rw [mul_pow,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  convert h using 2
  norm_num [batch]

theorem batch_saving (hs : s.card = batch) (t : Finset J) (C : I → J → ℝ)
    (hC : ∀ i ∈ s, ∀ j ∈ t, |C i j| ≤ u i) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∃ (e : I → ℝ) (d : J → ℝ), (∀ i, |e i| = 1) ∧ (∀ j ∈ t, |d j| ≤ 1) ∧
      (∑ j ∈ t, w j * ∑ i ∈ s, |C i j-d j*(e i*u i)|) ≤
        (1-contraction)*mass u s * ∑ j ∈ t, w j := by
  obtain ⟨e,he,h⟩ := simultaneous s t (fun i j => w j*C i j)
  choose! d hd hd' using fun j hj => choose_column s (fun i => C i j) e
    (fun i hi => hC i hi j hj) he
  refine ⟨e,d,he,hd,?_⟩
  let L (j) := ∑ i ∈ s, |C i j|
  let V (j) := ∑ i ∈ s, (w j*C i j)^2
  let S (j) := ∑ i ∈ s, e i * (w j*C i j)
  have h₀ (j) (hj : j ∈ t) :
      2 * (w j * ∑ i ∈ s, |C i j-d j*(e i*u i)|) + |S j| ≤
        2*((1-contraction)*mass u s*w j) + Real.sqrt (V j)/4 := by
    have ha : w j*L j ≤ w j*mass u s :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => hC i hi j hj) (hw j)
    have hb : w j*L j ≤ (10:ℝ)^15 * Real.sqrt (V j) := by
      have hc := batch_cs hs (fun i => w j*C i j)
      simp only [abs_mul,abs_of_nonneg (hw j),← mul_sum] at hc
      exact hc
    have hc := mul_le_mul_of_nonneg_left (hd' j hj) (hw j)
    have heq : |S j| = w j * |∑ i ∈ s, e i*C i j| := by
      rw [← abs_of_nonneg (hw j),← abs_mul,mul_sum]
      exact congrArg abs (sum_congr rfl fun i _ => by ring)
    rw [heq]
    unfold L at ha hb
    unfold contraction
    linarith only [ha,hb,hc,Real.sqrt_nonneg (V j)]
  have hz := sum_le_sum h₀
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hz
  change (∑ j ∈ t, Real.sqrt (V j)/4) ≤ ∑ j ∈ t, |S j| at h
  linarith only [h,hz]

end CondensedAnalytic.OperatorIdeals.C1
