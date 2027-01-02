import LogFreeHybridLargeSieve.CoreLemmasGram
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace LogFreeHybridLargeSieve

variable {ι : Type} [Fintype ι]

theorem integrableWindow (T : ℝ) (y w : ι → ℝ) :
    MeasureTheory.Integrable (window T y w) := by
  unfold window
  refine MeasureTheory.integrable_finsetSum _ fun i _ => ?_
  exact (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
    (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))

theorem centerBound (y w : ι → ℝ) (f : ℝ → ℝ) (T Q N K C : ℝ)
    (ht : 0 < T) (hf : MeasureTheory.Integrable f)
    (h : ∀ z, f z ≤ C*(Q^2 + N/(K*T))*window T y w z) :
    T^2 * (∫ z, f z) ≤ C*(Q^2*T + N/K)*(∑ i, w i) := by
  have e := MeasureTheory.integral_mono hf
    ((integrableWindow T y w).const_mul (C*(Q^2+N/(K*T)))) h
  rw [MeasureTheory.integral_const_mul, windowMass T ht] at e
  apply le_trans (mul_le_mul_of_nonneg_left e (sq_nonneg T))
  rw [← div_div]
  field_simp
  exact le_rfl

theorem narrow (A R D C E M : ℝ) (hd : 0 < D) (hr : 0 < R)
    (f : ℝ → ℝ) (hf : MeasureTheory.IntegrableOn f (Set.Icc (-(1/(8*D))) (1/(8*D))))
    (h : ∀ t ∈ Set.Icc (-(1/(8*D))) (1/(8*D)), M/4 ≤ f t)
    (hproj : (∫ t in Set.Icc (-(1/(8*D))) (1/(8*D)), f t) ≤
      (1/(8*D))*C*(R + A^2/(R*(1/(8*D))))*E) :
    M ≤ 2*C*(R + 8*A^2*D/R)*E := by
  have e := (MeasureTheory.setIntegral_mono_on
    (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    hf measurableSet_Icc h).trans hproj
  rw [MeasureTheory.setIntegral_const, Real.volume_real_Icc, sub_neg_eq_add,
    max_eq_left (by positivity), smul_eq_mul, ← div_div] at e
  field_simp at e
  field_simp
  linarith

theorem partition (m : ℕ) (z : Fin m → ℂ) :
    ‖∑ i, z i‖^2 ≤ m * ∑ i, ‖z i‖^2 := by
  have e := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m => (1:ℝ))
    (fun i => ‖z i‖)
  simp at e
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans e

theorem shiftInvariant (q : ℕ) (m n a b c K : ℤ) (hm : K ∣ m-c*n) (ha : K ∣ a-c*b)
    (hu : Nat.Coprime q K.natAbs) :
    q.gcd (m*b-a*n).natAbs =
      q.gcd (((m-c*n)/K)*b-((a-c*b)/K)*n).natAbs := by
  rw [shift m n a b c K hm ha, Int.natAbs_mul, mul_comm K.natAbs,
    hu.symm.gcd_mul_right_cancel_right]

theorem primitiveGram (H : Conductors) (s : Finset ℕ) (l scale y z : ℝ) (a b : ℕ)
    (h : ∀ q ∈ s, 0 < q ∧ Nat.Coprime (a*b) q) :
    l * Real.sinc ((y-z)*l/2) / scale * (∑ q ∈ s, primitive a b q) =
      gram s l scale (-y) (-z) ((b:ℤ)-a) := by
  have e := swap s l scale y z a 1 b 1
  simp only [one_mul, mul_one] at e
  rw [e]
  unfold gram
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun q hq =>
    gramEntry H q a b (h q hq).1 (h q hq).2)
end LogFreeHybridLargeSieve
