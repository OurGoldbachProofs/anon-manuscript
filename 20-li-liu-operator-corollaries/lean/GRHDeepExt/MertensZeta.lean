module

public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import GRHDeepExt.MertensThird

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt.Mertens
noncomputable section
open Real Filter MeasureTheory
open ArithmeticFunction hiding log
open scoped Topology Classical

/-- The prime-power sum at the edge of absolute convergence. -/
def powerSum (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 ⌊t⌋₊, vonMangoldt n / (n * log n)

def mellinTerm (s : ℝ) (n : ℕ) : ℝ → ℝ :=
  (Set.Ici (n:ℝ)).indicator (fun t => (s-1) * (vonMangoldt n / (n * log n)) * t^(-s))

variable {s : ℝ}

lemma mellin_int (hs : 1 < s) (n : ℕ) :
    IntegrableOn (mellinTerm s n) (Set.Ioi 1) :=
  Integrable.indicator
    ((integrableOn_Ioi_rpow_of_lt (show -s < -1 by linarith) zero_lt_one).const_mul _)
    measurableSet_Ici

lemma mellin_one (hs : 1 < s) (n : ℕ) :
    (∫ t in Set.Ioi 1, mellinTerm s n t) = vonMangoldt n / ((n:ℝ)^s * log n) := by
  rcases lt_or_ge n 2 with hn|hn
  · interval_cases n <;> simp [mellinTerm, Set.indicator]
  have hn1 : 1 < (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hn' : Set.Ici (n:ℝ) ⊆ Set.Ioi 1 := fun _ ht => hn1.trans_le ht
  unfold mellinTerm
  rw [setIntegral_indicator measurableSet_Ici, Set.inter_eq_right.mpr hn',
    integral_Ici_eq_integral_Ioi, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) hn0, rpow_add_one hn0.ne', rpow_neg hn0.le]
  have hs' : -s + 1 ≠ 0 := by linarith
  have hlog := log_pos hn1
  field_simp
  ring

lemma mellin_nonneg (hs : 1 < s) (n : ℕ) (t : ℝ) : 0 ≤ mellinTerm s n t := by
  refine Set.indicator_nonneg (fun t ht => ?_) _
  have ht0 : 0 ≤ t := (Nat.cast_nonneg n).trans ht
  have hl := vonMangoldt_nonneg.trans (vonMangoldt_le_log (n := n))
  have hn : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  have := sub_pos.mpr hs
  positivity

lemma mellin_summable (hs : 1 < s) :
    Summable (fun n => ∫ t in Set.Ioi 1, ‖mellinTerm s n t‖) := by
  refine (summable_one_div_nat_rpow.mpr hs).of_nonneg_of_le
    (fun n => integral_nonneg (fun _ => norm_nonneg _)) ?_
  intro n
  simp only [Real.norm_of_nonneg (mellin_nonneg hs _ _), mellin_one hs]
  rcases lt_or_ge n 2 with hn|hn
  · interval_cases n <;> simp [Real.zero_rpow (by linarith : s ≠ 0)]
  have hn1 : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)^s := Real.rpow_pos_of_pos (by linarith) _
  have hl := log_pos hn1
  rw [div_le_div_iff₀ (by positivity) hp, one_mul, mul_comm (vonMangoldt n)]
  exact mul_le_mul_of_nonneg_left vonMangoldt_le_log hp.le

lemma mellin_sum (s t : ℝ) (ht : 1 < t) :
    (∑' n, mellinTerm s n t) = (s-1) * (powerSum t * t ^ (-s)) := by
  rw [tsum_eq_sum (s := Finset.Icc 2 ⌊t⌋₊) (by
    intro n hn
    rcases lt_or_ge n 2 with h|h
    · interval_cases n <;> simp [mellinTerm, Set.indicator]
    have hn' : t ∉ Set.Ici (n:ℝ) :=
      fun h' => hn (Finset.mem_Icc.mpr ⟨h,Nat.le_floor h'⟩)
    exact Set.indicator_of_notMem hn' _)]
  unfold powerSum
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : t ∈ Set.Ici (n:ℝ) :=
    (Nat.le_floor_iff (by linarith : 0 ≤ t)).mp (Finset.mem_Icc.mp hn).2
  rw [mellinTerm, Set.indicator_of_mem hn', mul_assoc]

/-- Mellin representation, with absolute summability checked before the interchange. -/
theorem log_zeta_integral (hs : 1 < s) :
    log (riemannZeta s).re = (s-1) * ∫ t in Set.Ioi 1, powerSum t * t^(-s) := by
  rw [log_riemannZeta_eq hs]
  simp_rw [← mellin_one hs]
  rw [integral_tsum_of_summable_integral_norm (mellin_int hs) (mellin_summable hs),
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi (fun t h => mellin_sum s t h)

end
end GRHDeepExt.Mertens
