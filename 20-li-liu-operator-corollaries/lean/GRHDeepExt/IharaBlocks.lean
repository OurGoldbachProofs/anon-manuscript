module

/- Abel summation adapted from GRHDeep.LogLBlocks (Apache-2.0).
   The weight now gives the logarithmic derivative on the real axis. -/
public import GRHDeepExt.IharaPrefix

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt
noncomputable section
open GRHPillars Finset ArithmeticFunction
open scoped Classical

namespace Ihara
open GRHDeep.LogL

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

def weight (s : ℝ) (n : ℕ) : ℝ := (n : ℝ)^(-s)

def weighted (s : ℝ) (n : ℕ) : ℂ :=
  ∑ i ∈ Icc 1 n, χ i * (vonMangoldt i : ℂ) * (weight s i : ℂ)

def edge (s : ℝ) (n : ℕ) : ℂ := prefixSum χ n * (weight s n : ℂ)

def step (s : ℝ) (n : ℕ) : ℂ :=
  prefixSum χ n * ((weight s n - weight s (n+1) : ℝ) : ℂ)

theorem abel (s : ℝ) {Y K : ℕ} (hk : Y ≤ K) :
    weighted χ s K - weighted χ s Y =
      edge χ s K - edge χ s Y + ∑ n ∈ Ico Y K, step χ s n := by
  induction K, hk using Nat.le_induction with
  | base => simp
  | succ K hk ih =>
    rw [sum_Ico_succ_top hk]
    rw [show weighted χ s (K+1) = weighted χ s K +
        χ (K+1 : ℕ) * (vonMangoldt (K+1) : ℂ) * weight s (K+1) from
      sum_Icc_succ_top (by omega) (fun n => χ n * (vonMangoldt n : ℂ) * (weight s n : ℂ))]
    rw [add_sub_right_comm, ih]
    unfold edge step
    rw [show prefixSum χ (K+1) = prefixSum χ K +
        χ (K+1 : ℕ) * (vonMangoldt (K+1) : ℂ) from
      sum_Icc_succ_top (by omega) (fun n => χ n * (vonMangoldt n : ℂ)), Complex.ofReal_sub]
    ring

/-- Uniform Dirichlet test on a finite block, without differentiating the weight. -/
theorem block_abel {s : ℝ} (hs : 1 ≤ s) {Y K : ℕ} (hY : 2 ≤ Y) (hk : Y ≤ K)
    {B : ℝ} (hb : ∀ n ∈ Icc Y K, ‖prefixSum χ n‖ ≤ B) :
    ‖weighted χ s K - weighted χ s Y‖ ≤ 2 * B * weight s Y := by
  have hp (n : ℕ) (hn : Y ≤ n) : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have he (n : ℕ) (hn : n ∈ Icc Y K) : ‖edge χ s n‖ ≤ B * weight s n := by
    have hw : 0 ≤ weight s n := by unfold weight; positivity
    rw [edge, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right (hb n hn) hw
  have ht : ‖∑ n ∈ Ico Y K, step χ s n‖ ≤ B * (weight s Y - weight s K) := by
    apply (norm_sum_le _ _).trans
    rw [← neg_sub, ← sum_Ico_sub (weight s) hk, ← sum_neg_distrib, mul_sum]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨hl, hu⟩ := mem_Ico.mp hn
    have hn0 := zero_lt_one.trans (hp n hl)
    have hn1 : (n:ℝ) ≤ (↑(n+1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
    have hw : weight s (n+1) ≤ weight s n :=
      Real.rpow_le_rpow_of_nonpos hn0 hn1 (by linarith : -s ≤ 0)
    rw [step, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hw), neg_sub]
    exact mul_le_mul_of_nonneg_right (hb n (mem_Icc.mpr ⟨hl,hu.le⟩)) (sub_nonneg.mpr hw)
  rw [abel χ s hk]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add (he K (mem_Icc.mpr ⟨hk,le_rfl⟩))
      (he Y (mem_Icc.mpr ⟨le_rfl,hk⟩)))) ht).trans_eq ?_)
  ring

/-- A factor of 64 makes the error on consecutive blocks decrease geometrically. -/
def budget (q N : ℕ) : ℝ :=
  2 * 10^17 * Real.log (3 * (q:ℝ) * N) * Real.log (3 * (N:ℝ)) / Real.sqrt N

variable [NeZero q]

theorem log_scale {N : ℕ} (hN : 64 ≤ N) :
    Real.log (3 * (↑(64*N : ℕ) : ℝ)) ≤ 2 * Real.log (3 * (N:ℝ)) := by
  simpa only [Nat.cast_one, mul_one] using (scale (q := 1) hN).2

theorem budget_half {N : ℕ} (hN : 64 ≤ N) :
    budget q (64*N) ≤ budget q N / 2 := by
  have hn : (64:ℝ) ≤ N := by exact_mod_cast hN
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_neZero q
  have hu : (N:ℝ) ≤ (↑(64*N : ℕ):ℝ) := by exact_mod_cast (show N ≤ 64*N by omega)
  have hh : 0 ≤ Real.log (3 * (q:ℝ) * ↑(64*N : ℕ)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  have hp : 0 ≤ Real.log (3 * (↑(64*N : ℕ):ℝ)) := Real.log_nonneg (by linarith)
  obtain ⟨hs, he⟩ := scale (q := q) hN
  have hpos : 0 ≤ Real.log (3 * (q:ℝ) * N) := by linarith
  have hh' := log_scale hN
  unfold budget
  rw [hs]
  calc
    _ ≤ 2 * 10^17 * (2 * Real.log (3 * (q:ℝ) * N)) * (2 * Real.log (3 * (N:ℝ))) /
        (8 * Real.sqrt N) := by gcongr
    _ = _ := by ring

theorem block_bound (hg : PrimitiveGRH) (hχ : χ ≠ 1) {s : ℝ} (hs : 1 ≤ s)
    {N K : ℕ} (hN : 64 ≤ N) (hk : N ≤ K) (hk' : K ≤ 64*N) :
    ‖weighted χ s K - weighted χ s N‖ ≤ budget q N / 2 := by
  have hn : (64:ℝ) ≤ N := by exact_mod_cast hN
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_neZero q
  have hl : 0 ≤ Real.log (3 * (N:ℝ)) := Real.log_nonneg (by linarith)
  have hl' : 0 ≤ Real.log (3 * (q:ℝ) * N) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  obtain ⟨hroot, hlog⟩ := scale (q := q) hN
  have hB (n : ℕ) (h : n ∈ Icc N K) : ‖prefixSum χ n‖ ≤
      10^15 * (8 * Real.sqrt N) * (2 * Real.log (3 * (q:ℝ) * N)) * (2 * Real.log (3 * (N:ℝ))) := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    have hu : (n:ℝ) ≤ (↑(64*N : ℕ):ℝ) := Nat.cast_le.mpr (h2.trans hk')
    have h8 : (8:ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
    have ht := psi_mixed hg χ hχ h8
    rw [Nat.floor_natCast] at ht
    have ht' : 0 ≤ Real.log (3 * (n:ℝ)) := Real.log_nonneg (by linarith)
    have hm' := (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 3))).trans (log_scale hN)
    have hp : 0 ≤ Real.log (3 * (q:ℝ) * n) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
    have hr := (Real.sqrt_le_sqrt hu).trans_eq hroot
    have hm := (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 3 * q))).trans hlog
    refine ht.trans ?_
    gcongr
  have hw : weight s N ≤ (N:ℝ)⁻¹ := by
    unfold weight
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs)
  refine (block_abel χ hs (by omega) hk hB).trans
    ((mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_)
  have hr := Real.sq_sqrt (show 0 ≤ (N:ℝ) by positivity)
  unfold budget
  field_simp
  rw [hr]
  linarith only [show 0 ≤ (N:ℝ) * Real.log (3 * (q:ℝ) * N) * Real.log (3 * (N:ℝ)) by positivity]

theorem finite_tail (hg : PrimitiveGRH) (hχ : χ ≠ 1) {s : ℝ} (hs : 1 ≤ s)
    {N K : ℕ} (hN : 64 ≤ N) (hk : N ≤ K) :
    ‖weighted χ s K - weighted χ s N‖ ≤ budget q N := by
  by_cases h : K ≤ 64*N
  · have hb := block_bound χ hg hχ hs hN hk h
    linarith only [hb, norm_nonneg (weighted χ s K - weighted χ s N)]
  have hk' : 64*N ≤ K := by omega
  have hb := block_bound χ hg hχ hs hN (show N ≤ 64*N by omega) le_rfl
  have hc := finite_tail hg hχ hs (show 64 ≤ 64*N by omega) hk'
  rw [← dist_eq_norm] at hb hc ⊢
  exact (dist_triangle _ (weighted χ s (64*N)) _).trans
    ((add_le_add (hc.trans (budget_half hN)) hb).trans_eq (by ring))
termination_by K - N
decreasing_by omega

end Ihara
end
end GRHDeepExt
