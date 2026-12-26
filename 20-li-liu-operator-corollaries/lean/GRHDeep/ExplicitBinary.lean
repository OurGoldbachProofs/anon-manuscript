module

/- Explicit constants in the Bessel argument and dyadic induction of
   GRHApplications.Representation and Global (Apache-2.0). -/
public import GRHDeep.BinaryArc
public import GRHDeep.BinaryRankin

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open GRHPillars GRHApplications Finset
open scoped ComplexConjugate Classical

namespace Binary

theorem coefficient (N : ℕ) (hN : (10^38)^2 ≤ N) (m : ℕ) (hm : m ∈ exceptions (4*N) (8*N)) :
    (N:ℝ) / 2 ≤ ‖coeff (discrepancy N) m‖ := by
  obtain ⟨hm', he, hn⟩ := mem_filter.mp hm
  obtain ⟨hl, hu⟩ := mem_Icc.mp hm'
  have hs := singular_explicit N hN m hl hu he
  have hz : coeff (discrepancy N) m =
      coeff (modelSquare N) m - coeff (fun x => primeSum N x ^ 2) m := by
    simp only [discrepancy, coeff, sub_mul]
    have hc := Complex.continuous_conj.comp (freq_cont m)
    exact intervalIntegral.integral_sub (((modelSquare_cont N).mul hc).intervalIntegrable _ _)
      ((((prime_cont N).pow 2).mul hc).intervalIntegrable _ _)
  rw [hz, coeff_prime_zero hn, sub_zero, coeff_modelSquare]
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_ofReal_mul, div_eq_mul_one_div]
  exact mul_le_mul (pairMass_lower hl hu) hs (by norm_num)
    ((Nat.cast_nonneg _).trans (pairMass_lower hl hu))

theorem exceptional_block (hg : PrimitiveGRH) (N : ℕ) (hN : (10^38)^2 ≤ N) :
    ((exceptions (4*N) (8*N)).card : ℝ) ≤
      10^44 * Real.sqrt N * Real.log (3 * (N:ℝ)) ^ 5 := by
  have hn : 16 ≤ N := le_trans (by norm_num) hN
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine le_of_mul_le_mul_right (le_trans ?_ (discrepancy_mean_square hg N hn)) (by positivity)
  refine le_trans ?_ (coeff_bessel (exceptions (4*N) (8*N)) _ (discrepancy_cont N))
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun m hm => pow_le_pow_left₀ (by positivity) (coefficient N hN m hm) 2

/-- Shared dyadic summation. For small prefixes, charge their square root
against the constant rather than paying for the entire cutoff. -/
theorem global_of_block (k : ℕ) {C D : ℝ} (hC : 0 < C) (hc : C ≤ D/4) (hmin : 10^39 ≤ D)
    (hb : ∀ N : ℕ, (10^38)^2 ≤ N → ((exceptions (4*N) (8*N)).card : ℝ) ≤
      C * Real.sqrt N * Real.log (3*(N:ℝ))^k) (X : ℕ) (hX : 8 ≤ X) :
    ((exceptions 4 X).card : ℝ) ≤ D * Real.sqrt X * Real.log (3*(X:ℝ))^k := by
  let M : ℕ := 8 * (10^38)^2
  have hD : 0 < D := by linarith only [hC,hc]
  have hM : 64 ≤ M := by unfold M; norm_num
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    have hx := hX
    have hxR : (8 : ℝ) ≤ X := by exact_mod_cast hx
    have hl : 1 ≤ Real.log (3 * (X:ℝ)) := one_le_log (by linarith)
    by_cases hXM : X ≤ M
    · have hcard : (exceptions 4 X).card ≤ X := by
        refine le_trans (card_filter_le _ _) ?_
        rw [Nat.card_Icc]
        omega
      have hs : Real.sqrt X ≤ D := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨hD.le, (Nat.cast_le.mpr hXM).trans ?_⟩
        refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hmin 2)
        unfold M
        norm_num
      calc
        _ ≤ (X:ℝ) := Nat.cast_le.mpr hcard
        _ = Real.sqrt X * Real.sqrt X * 1 := by rw [mul_one, Real.mul_self_sqrt (by positivity)]
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hs (by positivity))
          (one_le_pow₀ hl) zero_le_one (by positivity)
    have hx64 : 64 < X := lt_of_le_of_lt hM (lt_of_not_ge hXM)
    have hxN : 8 * (10^38)^2 < X := lt_of_not_ge hXM
    let N := (X + 7) / 8
    have hN : 8 ≤ N := by unfold N; omega
    have hN₀ : (10^38)^2 ≤ N := by unfold N; omega
    have hx8 : X ≤ 8*N := by unfold N; omega
    have h4x : 16*(4*N) ≤ 9*X := by unfold N; omega
    have hs : Real.sqrt (↑(4*N : ℕ)) ≤ (3/4) * Real.sqrt X := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have he : (16:ℝ) * ↑(4*N : ℕ) ≤ 9 * X := by exact_mod_cast h4x
      linarith
    have logs (m : ℕ) (hm : 8 ≤ m) (hu : m ≤ X) :
        0 ≤ Real.log (3 * (m:ℝ)) ∧ Real.log (3 * (m:ℝ)) ≤ Real.log (3 * (X:ℝ)) := by
      have hmr : (8 : ℝ) ≤ m := by exact_mod_cast hm
      refine ⟨Real.log_nonneg (by linarith), Real.log_le_log (by positivity) ?_⟩
      gcongr
    obtain ⟨hl4, hu4⟩ := logs (4*N) (by omega) (by omega)
    obtain ⟨hlN, huN⟩ := logs N hN (by omega)
    have hsum := exceptions_split X N hx8
    have hn : Real.sqrt N ≤ Real.sqrt X :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show N ≤ X by omega))
    calc
      _ ≤ ((exceptions 4 (4*N)).card : ℝ) + (exceptions (4*N) (8*N)).card :=
        by exact_mod_cast hsum
      _ ≤ D * Real.sqrt (↑(4*N : ℕ)) * Real.log (3 * ↑(4*N : ℕ)) ^ k +
          C * Real.sqrt N * Real.log (3 * (N:ℝ)) ^ k :=
        add_le_add (ih (4*N) (by omega) (by omega)) (hb N hN₀)
      _ ≤ D * (3/4 * Real.sqrt X) * Real.log (3 * (X:ℝ)) ^ k +
          D/4 * Real.sqrt X * Real.log (3 * (X:ℝ)) ^ k := by gcongr
      _ = _ := by ring

end Binary

/-- An absolute numerical bound for even exceptions in the closed prefix. -/
theorem binary_goldbach_exceptional_explicit (hg : PrimitiveGRH) (X : ℕ) (hX : 8 ≤ X) :
    ((exceptions 4 X).card : ℝ) ≤ 10^45 * Real.sqrt X * Real.log (3 * (X:ℝ)) ^ 5 :=
  Binary.global_of_block 5 (by positivity) (by norm_num) (by norm_num)
    (Binary.exceptional_block hg) X hX

end
end GRHDeep
