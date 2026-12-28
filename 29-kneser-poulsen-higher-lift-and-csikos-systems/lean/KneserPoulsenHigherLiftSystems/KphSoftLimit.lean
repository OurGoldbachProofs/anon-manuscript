import KneserPoulsenHigherLiftSystems.KphSoftSlice
import KneserPoulsenHigherLiftSystems.KphFibre

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Soft

variable {ι : Type} [Fintype ι] [Nonempty ι] {d : ℕ}
    (p : ι → Space d) (w : ι → ℝ)

def temp (meet : Bool) (n : ℕ) : ℝ := if meet then ↑n+1 else -(↑n+1)

theorem temp_ne (meet : Bool) (n : ℕ) : temp meet n ≠ 0 := by
  have h : 0 < (n:ℝ)+1 := by positivity
  cases meet
  · exact (neg_lt_zero.mpr h).ne
  · exact h.ne'

theorem obs_bound {a : ℝ} (ha : 1 ≤ a ∨ a ≤ -1) (x : Space d) :
    ‖obs a (total a w p x)‖ ≤ total (-1) w p x := by
  have ht := total_pos a w p x
  have h1 : (1+total a w p x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hp : 0 < (1+total a w p x)⁻¹ := by positivity
  rw [Real.norm_eq_abs]
  by_cases hx : ∃ i, ‖x-p i‖^2 ≤ w i
  · obtain ⟨i,hi⟩ := hx
    apply le_trans _ (weight_le_total _ _ _ _ i)
    have h : 1 ≤ weight (-1) w p x i := Real.one_le_exp_iff.mpr (by linarith)
    unfold obs offset
    split <;> rw [abs_le] <;> constructor <;> linarith
  push Not at hx
  rcases ha with h | h
  · obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    have hwi := weight_pos a w p x i
    unfold obs offset
    rw [ite_eq_left (show 0 < a by linarith),sub_zero,abs_of_pos hp]
    refine le_trans ?_ (weight_le_total _ _ _ _ i)
    rw [← one_div]
    refine (one_div_le_one_div_of_le hwi (weight_le a w p x i)).trans ?_
    unfold weight
    rw [one_div,← Real.exp_neg,Real.exp_le_exp]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_pos.mpr (hx i)).le]
  · unfold obs offset
    rw [ite_eq_right (show ¬0 < a by linarith),abs_of_nonpos (by linarith)]
    have he : -((1+total a w p x)⁻¹ - 1) = total a w p x / (1+total a w p x) := by
      field_simp
      ring
    rw [he]
    refine (div_le_self ht.le (le_add_of_nonneg_right ht.le)).trans ?_
    exact Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right h (sub_pos.mpr (hx i)).le)

omit [Nonempty ι] in
theorem dominates : MeasureTheory.Integrable (total (-1) w p) MeasureTheory.volume := by
  apply MeasureTheory.integrable_finsetSum
  intro i _
  have h := ((gauss (show (0:ℝ) < 1 by norm_num)).comp_add_right (-(p i))).const_mul
    (Real.exp (w i))
  have eq (x : Space d) : weight (-1) w p x i =
      Real.exp (w i) * Real.exp (-(1:ℝ)*‖x+ -p i‖^2) := by
    rw [weight,← Real.exp_add,← sub_eq_add_neg]
    congr 1
    ring
  simp_rw [eq]
  exact h

def orient (meet : Bool) : ℝ := if meet then 1 else -1

omit [Nonempty ι] in
theorem pointwise (meet : Bool) (x : Space d)
    (hx : ∀ i, ‖x-p i‖^2 ≠ w i+0) :
    Filter.Tendsto (fun n => obs (temp meet n) (total (temp meet n) w p x))
      Filter.atTop (nhds (orient meet * (locus meet p w 0).indicator (1 : Space d → ℝ) x)) := by
  let b (i : ι) := orient meet * (‖x-p i‖^2 - w i)
  have ht : Filter.Tendsto (fun n : ℕ => (n:ℝ)+1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ n+1 by linarith)
      tendsto_natCast_atTop_atTop
  have he (n : ℕ) (i : ι) :
      weight (temp meet n) w p x i = Real.exp (((n:ℝ)+1)*b i) := by
    unfold weight b
    cases meet <;> simp [temp,orient]
    ring
  have hoff (n) : offset (temp meet n) = if meet then 0 else 1 := by
    cases meet <;> simp only [offset,temp,Bool.false_eq_true,↓reduceIte]
    · exact ite_eq_right (by linarith only [Nat.cast_nonneg (α := ℝ) n])
    · exact ite_eq_left (by positivity)
  simp only [obs,hoff]
  by_cases h : ∃ i, 0 < b i
  · obtain ⟨i,hi⟩ := h
    have hu : Filter.Tendsto (fun n => 1+total (temp meet n) w p x) Filter.atTop Filter.atTop := by
      apply Filter.tendsto_atTop_mono _ (Real.tendsto_exp_atTop.comp (ht.atTop_mul_const hi))
      intro n
      simpa only [Function.comp_apply,← he,den] using weight_le (temp meet n) w p x i
    have hh := hu.inv_tendsto_atTop.sub (tendsto_const_nhds (x := if meet then (0:ℝ) else 1))
    cases meet
    · have hm : x ∈ locus false p w 0 := by
        simp only [b,orient,Bool.false_eq_true,↓reduceIte] at hi
        exact ⟨i,by linarith⟩
      simpa only [Pi.inv_apply,Set.indicator_of_mem hm,Pi.one_apply,orient,
        Bool.false_eq_true,↓reduceIte,mul_one,zero_sub] using hh
    · have hm : x ∉ locus true p w 0 := by
        simp only [b,orient,↓reduceIte] at hi
        intro hm
        have hle : ‖x-p i‖^2 ≤ w i+0 := hm i
        linarith
      simpa only [Pi.inv_apply,Set.indicator_of_notMem hm,mul_zero,↓reduceIte,sub_zero] using hh
  push Not at h
  have hneg (i) : b i < 0 := by
    have hn : b i ≠ 0 := mul_ne_zero (by cases meet <;> norm_num [orient])
      (sub_ne_zero.mpr (by simpa only [add_zero] using hx i))
    exact lt_of_le_of_ne (h i) hn
  have hz : Filter.Tendsto (fun n => total (temp meet n) w p x) Filter.atTop (nhds 0) := by
    have hi (i : ι) (_ : i ∈ Finset.univ) :
        Filter.Tendsto (fun n => weight (temp meet n) w p x i) Filter.atTop (nhds 0) := by
      simp_rw [he]
      exact Real.tendsto_exp_atBot.comp (ht.atTop_mul_const_of_neg (hneg i))
    simpa only [total,Finset.sum_const_zero] using tendsto_finsetSum (a := fun _ => 0)
      (f := fun i n => weight (temp meet n) w p x i) Finset.univ hi
  have hh := ((hz.const_add 1).inv₀ (by norm_num)).sub
    (tendsto_const_nhds (x := if meet then (0:ℝ) else 1))
  cases meet
  · have hm : x ∉ locus false p w 0 := by
      rintro ⟨i,hi⟩
      have hn := hneg i
      simp only [b,orient,Bool.false_eq_true,↓reduceIte] at hn
      linarith
    simpa only [Set.indicator_of_notMem hm,mul_zero,Bool.false_eq_true,↓reduceIte,add_zero,
      inv_one,sub_self] using hh
  · have hm : x ∈ locus true p w 0 := by
      intro i
      have hn := hneg i
      simp only [b,orient,↓reduceIte] at hn
      linarith
    simpa only [Set.indicator_of_mem hm,Pi.one_apply,orient,↓reduceIte,add_zero,inv_one,
      one_mul,sub_zero] using hh

theorem limit [NeZero d] (meet : Bool) :
    Filter.Tendsto (fun n => ∫ x, obs (temp meet n) (total (temp meet n) w p x))
      Filter.atTop (nhds (orient meet * baseMass meet p w 0)) := by
  have h : orient meet * baseMass meet p w 0 =
      ∫ x, orient meet * (locus meet p w 0).indicator (1 : Space d → ℝ) x := by
    rw [MeasureTheory.integral_const_mul,MeasureTheory.integral_indicator_one
      (locus_compact meet p w 0).measurableSet]
    rfl
  rw [h]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (total (-1) w p)
    (fun n => ?_) (dominates p w) (fun n => MeasureTheory.ae_of_all _ (fun x => ?_))
    ((away p w 0).mono (pointwise p w meet))
  · exact (((den_cont (temp meet n) w p).inv₀ (fun x => (den_pos _ _ _ x).ne')).sub
      continuous_const).aestronglyMeasurable
  · apply obs_bound
    cases meet <;> simp [temp]

end Soft

end KneserPoulsenHigherLiftSystems
