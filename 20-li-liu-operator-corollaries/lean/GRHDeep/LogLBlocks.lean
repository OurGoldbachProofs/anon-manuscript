module

/- Ordered Abel summation adapted from GRHPillars.TwistTail (Apache-2.0). -/
public import GRHApplications.LinnikInterval

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open GRHPillars Finset ArithmeticFunction
open scoped Classical

namespace LogL

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

def prefixSum (n : ℕ) : ℂ := ∑ i ∈ Icc 1 n, χ i * (vonMangoldt i : ℂ)

def weight (s : ℝ) (n : ℕ) : ℝ := (n : ℝ)^(-s) / Real.log n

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
    have hl := Real.log_pos (hp n (mem_Icc.mp hn).1)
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
      div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_nonpos hn0 hn1 (by linarith : -s ≤ 0))
        (Real.log_pos (hp n hl)) (Real.log_le_log hn0 hn1)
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
  2 * 10^19 * Real.log (3 * (q:ℝ) * N)^2 / (Real.sqrt N * Real.log N)

variable [NeZero q]

theorem scale {N : ℕ} (hN : 64 ≤ N) :
    Real.sqrt (↑(64*N : ℕ)) = 8 * Real.sqrt N ∧
    Real.log (3 * (q:ℝ) * ↑(64*N : ℕ)) ≤ 2 * Real.log (3 * (q:ℝ) * N) := by
  have hx : (64:ℝ) ≤ N := by exact_mod_cast hN
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_neZero q
  have ht : (64:ℝ) ≤ 3 * (q:ℝ) * N := by nlinarith only [hx, hq]
  push_cast
  constructor
  · rw [Real.sqrt_mul (by norm_num), show Real.sqrt 64 = 8 by norm_num]
  rw [show 3 * (q:ℝ) * (64 * N) = 64 * (3 * (q:ℝ) * N) by ring,
    Real.log_mul (by norm_num) (by positivity), two_mul]
  exact add_le_add (Real.log_le_log (by norm_num) ht) le_rfl

theorem budget_half {N : ℕ} (hN : 64 ≤ N) :
    budget q (64*N) ≤ budget q N / 2 := by
  have hn : (64:ℝ) ≤ N := by exact_mod_cast hN
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_neZero q
  have hu : (N:ℝ) ≤ (↑(64*N : ℕ):ℝ) := by exact_mod_cast (show N ≤ 64*N by omega)
  have hl : 0 < Real.log N := Real.log_pos (by linarith)
  have hh : 0 ≤ Real.log (3 * (q:ℝ) * ↑(64*N : ℕ)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  obtain ⟨hs, he⟩ := scale (q := q) hN
  unfold budget
  rw [hs]
  calc
    _ ≤ 2 * 10^19 * (2 * Real.log (3 * (q:ℝ) * N))^2 / (8 * Real.sqrt N * Real.log N) := by
      gcongr
    _ = _ := by ring

theorem block_bound (hg : PrimitiveGRH) (hχ : χ ≠ 1) {s : ℝ} (hs : 1 ≤ s)
    {N K : ℕ} (hN : 64 ≤ N) (hk : N ≤ K) (hk' : K ≤ 64*N) :
    ‖weighted χ s K - weighted χ s N‖ ≤ budget q N / 2 := by
  have hn : (64:ℝ) ≤ N := by exact_mod_cast hN
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_neZero q
  have hl : 0 < Real.log N := Real.log_pos (by linarith)
  obtain ⟨hroot, hlog⟩ := scale (q := q) hN
  have hB (n : ℕ) (h : n ∈ Icc N K) : ‖prefixSum χ n‖ ≤
      10^17 * (8 * Real.sqrt N) * (2 * Real.log (3 * (q:ℝ) * N))^2 := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    have hu : (n:ℝ) ≤ (↑(64*N : ℕ):ℝ) := Nat.cast_le.mpr (h2.trans hk')
    have h4 : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
    have ht := psi_character hg n h4 q χ
    rw [Nat.floor_natCast, ite_eq_right hχ, zero_mul, sub_zero] at ht
    have hp : 0 ≤ Real.log (3 * (q:ℝ) * n) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
    have hr := (Real.sqrt_le_sqrt hu).trans_eq hroot
    have hm := (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 3 * q))).trans hlog
    refine ht.trans ?_
    gcongr
    exact psiConstant_le
  have hw : weight s N ≤ (N:ℝ)⁻¹ / Real.log N := by
    unfold weight
    rw [← Real.rpow_neg_one]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs)) hl.le
  refine (block_abel χ hs (by omega) hk hB).trans
    ((mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_)
  have hr := Real.sq_sqrt (show 0 ≤ (N:ℝ) by positivity)
  unfold budget
  field_simp
  rw [hr]
  linarith only [show 0 ≤ (N:ℝ) * Real.log (3 * (q:ℝ) * N)^2 by positivity]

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

end LogL
end
end GRHDeep
