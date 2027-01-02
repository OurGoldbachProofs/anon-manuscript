import LogFreeHybridLargeSieve.Defs
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace LogFreeHybridLargeSieve

theorem inversion (f : ℕ → ℤ) (D q : ℕ) (hq : 0 < q)
    (h : ∀ n > 0, ∑ d ∈ n.divisors, f d =
      if n ∣ D then (n.totient : ℤ) else 0) : f q = entry q D := by
  have hi := ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq.mp h q hq
  rw [← hi, Nat.sum_divisorsAntidiagonal' (fun a b =>
    ArithmeticFunction.moebius a • (if b ∣ D then (b.totient : ℤ) else 0))]
  have hs : (q.gcd D).divisors = q.divisors.filter (· ∣ D) := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hq.ne', (Nat.gcd_pos_of_pos_left D hq).ne']
  simp [entry, hs, Finset.sum_filter, mul_ite]

theorem swap (s : Finset ℕ) (l scale y z : ℝ) (m n a b : ℤ) :
    gram s l scale (-y) (-z) (n*a-b*m) = gram s l scale y z (m*b-a*n) := by
  unfold gram
  rw [show n*a-b*m = -(m*b-a*n) by ring, Int.natAbs_neg,
    show (-y - -z)*l/2 = -((y-z)*l/2) by ring, Real.sinc_neg]

theorem orthogonal {K : ℕ} [NeZero K] (a b : ZMod K) (ha : IsUnit a) :
    ∑ χ : DirichletCharacter ℂ K, χ a⁻¹ * χ b =
      if a = b then (K.totient : ℂ) else 0 :=
  DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b

theorem zeroColumn {q : ℕ} (χ : DirichletCharacter ℂ q) (m n : ZMod q)
    (h : ¬ IsUnit (m*n)) : χ m * star (χ n) = 0 := by
  by_cases hm : IsUnit m
  · rw [χ.map_nonunit (show ¬ IsUnit n from fun hn => h (hm.mul hn))]
    simp
  rw [χ.map_nonunit hm, zero_mul]

theorem shift (m n a b c K : ℤ) (hm : K ∣ m-c*n) (ha : K ∣ a-c*b) :
    m*b-a*n = K*(((m-c*n)/K)*b-((a-c*b)/K)*n) := by
  rw [mul_sub, ← mul_assoc, Int.mul_ediv_cancel' hm, ← mul_assoc, Int.mul_ediv_cancel' ha]
  ring

theorem windowMass {ι : Type} [Fintype ι] (T : ℝ) (hT : 0 < T) (y w : ι → ℝ) :
    (∫ z, window T y w z) = (∑ i, w i) / T := by
  unfold window
  rw [MeasureTheory.integral_finsetSum, Finset.sum_div]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.setIntegral_const, Real.volume_real_Icc, smul_eq_mul,
      show y i + 1/(2*T) - (y i - 1/(2*T)) = 1/T by ring,
      max_eq_left (by positivity)]
    ring
  intro i _
  exact (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
    (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
end LogFreeHybridLargeSieve
