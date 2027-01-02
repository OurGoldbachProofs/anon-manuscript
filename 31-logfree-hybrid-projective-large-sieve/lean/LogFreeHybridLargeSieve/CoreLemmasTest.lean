import LogFreeHybridLargeSieve.CoreLemmasPrime
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace LogFreeHybridLargeSieve

theorem logSize (q d i : ℕ) (hq : 0 < q) (hi : i < d) :
    0 ≤ Real.log (U q (i+1)) ∧
    Real.log (U q (i+1)) ≤ (d : ℝ)*q.size*Real.log 2 := by
  have h := growth q i hq
  have hp : (1 : ℝ) ≤ U q (i+1) := by exact_mod_cast h.1
  refine ⟨Real.log_nonneg hp, ?_⟩
  have hu : U q (i+1) ≤ (2^q.size)^d := h.2.1.trans
    ((Nat.pow_le_pow_left (Nat.lt_size_self q) i).trans
      (Nat.pow_le_pow_right (by positivity) hi.le))
  have he : (U q (i+1) : ℝ) ≤ ((2:ℝ)^q.size)^d := by exact_mod_cast hu
  have e := Real.log_le_log (by linarith) he
  rwa [Real.log_pow, Real.log_pow, ← mul_assoc] at e

def testRatio (q n : ℕ) (L : ℝ) (y : Fin n → ℝ) :=
  ((q : ℝ)-2) * (∫ t in Set.Icc (1/(2*(q:ℝ)^2)) (1/(q:ℝ)^2),
    ‖∑ i, Complex.exp (↑(t * y i) * Complex.I)‖^2) / (n*(1+L))

theorem testLower (q n : ℕ) (L : ℝ) (y : Fin n → ℝ) (hq : 5 ≤ q)
    (hl : 0 < L) (hu : L ≤ 1) (hn : q^2 < 2*(2*n)*q.size)
    (hy : ∀ i, |y i| ≤ (q:ℝ)^2*Real.log 2) :
    9*((q:ℝ)-2)/(256*q.size) < testRatio q n L y := by
  have hp : 0 < q := by omega
  have hb := Nat.size_pos.mpr hp
  have hN : 0 < n := by
    by_contra! e
    have : n = 0 := by omega
    simp [this] at hn
  have hq' : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have hq2 : (q:ℝ)^2 < 2*(2*(n:ℝ))*q.size := by exact_mod_cast hn
  let S := Set.Icc (1/(2*(q:ℝ)^2)) (1/(q:ℝ)^2)
  let f := fun t : ℝ => ‖∑ i, Complex.exp (↑(t * y i) * Complex.I)‖^2
  have hi : (1/(2*(q:ℝ)^2))*(3*(n:ℝ)/4)^2 ≤ ∫ t in S, f t := by
    have hi : MeasureTheory.IntegrableOn f S :=
      (show Continuous f by unfold f; fun_prop).continuousOn.integrableOn_Icc
    have h := MeasureTheory.setIntegral_mono_on
      (MeasureTheory.integrableOn_const (C := (3*(n:ℝ)/4)^2)
        (s := S) (μ := MeasureTheory.volume) (by unfold S; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      hi measurableSet_Icc
    have e : 1/(q:ℝ)^2-1/(2*(q:ℝ)^2) = 1/(2*(q:ℝ)^2) := by ring
    rw [MeasureTheory.setIntegral_const, Real.volume_real_Icc, e,
      max_eq_left (by positivity), smul_eq_mul] at h
    apply h
    intro t ht
    refine coherent (fun i => t*y i) fun i => ?_
    rw [abs_mul, abs_of_nonneg (le_trans (by positivity) ht.1)]
    exact (mul_le_mul ht.2 (hy i) (abs_nonneg _) (by positivity)).trans
      (by field_simp; exact le_rfl)
  unfold testRatio
  apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi (by linarith : 0 ≤ (q:ℝ)-2)) (by positivity : 0 ≤ (n:ℝ)*(1+L)))
  have hm : 0 < (q : ℝ)-2 := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg (q:ℝ))]
end LogFreeHybridLargeSieve
