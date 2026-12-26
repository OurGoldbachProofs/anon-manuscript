import CondensedCrown.ShellEigen

noncomputable section
open Finset Module Matrix CondensedZenith.Fake CondensedDeep.Grass
open scoped Classical
namespace CondensedCrown.Shell

variable {q l b : ℕ} [Fact q.Prime] {U Y : Type}
    [AddCommGroup U] [Module (ZMod q) U] [Fintype U]
    [AddCommGroup Y] [Module (ZMod q) Y] [Fintype Y]
variable [Fintype (U →ₗ[ZMod q] Y)]

variable (hq : 5 ≤ q) (hu : finrank (ZMod q) U = l)
    (hy : finrank (ZMod q) Y = b) (hs : 4*l ≤ 3*b)

open CondensedApex.Projection

def forces (b l : ℕ) (T : Mat (q := q) U Y) :=
    let c := signal q U Y b l
    let N := size q U Y
    let D := normCap l
    (|c| * N / 2)^2 ≤ T.rank * (2*(c^2 * (D * N) + D^2 * energy (T-table full)))

variable (T : Mat (q := q) U Y)
include hq hu hy hs

theorem trace_test
    (hc : |signal q U Y b l| * size q U Y / 2 ≤ |(W b * T).trace|) : forces b l T := by
  obtain ⟨t,ht,hd,he⟩ := square hq hu hy hs
  exact obstruction (transpose b) he (diagonal b) (open_action hq hu hy hs) ht hd hc

/-- The table can have arbitrary signs and can mix source and target coordinates.
There is no pointwise assumption on its error. -/
theorem moment_test (hc :
    (size q U Y * normCap l) ^ (4/7:ℝ) * (mass (T-table full) (7/3)) ^ (3/7:ℝ)
    ≤ |signal q U Y b l| * size q U Y / 2) : forces b l T := by
  apply trace_test hq hu hy hs
  have hm := trace_holder (W b) (T-table full)
  have h := hm.trans ((mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by unfold mass; positivity) (global_cap hq hu hy hs)
      (by norm_num : (0:ℝ) ≤ 4/7)) (by unfold mass; positivity)).trans hc)
  rw [Matrix.mul_sub,trace_sub,abs_sub_comm,open_action hq hu hy hs,trace_smul,
    smul_eq_mul,diagonal b] at h
  have ha := abs_sub_abs_le_abs_sub (signal q U Y b l * size q U Y) (W b * T).trace
  rw [abs_mul,abs_of_nonneg (by unfold size; positivity : 0 ≤ size q U Y)] at ha
  linarith only [ha,h]

/-- An average over the open cells alone suffices if singular differences give zero. -/
theorem supported_test
    (hzero : ∀ i j, ¬Function.Injective (i-j : U →ₗ[ZMod q] Y) → T i j = 0)
    (hav : |∑ i : U →ₗ[ZMod q] Y, ∑ j, table full i j| / 2 ≤ |∑ i, ∑ j, T i j|) :
    forces b l T := by
  have ht (M : Mat (q := q) U Y)
      (hm : ∀ i j, ¬Function.Injective (i-j : U →ₗ[ZMod q] Y) → M i j = 0) :
      (W b * M).trace = weight q b l * ∑ i, ∑ j, M i j := by
    rw [Matrix.trace,sum_comm (f := fun j i => M j i),mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply,Matrix.mul_apply,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : Function.Injective (j-i : U →ₗ[ZMod q] Y)
    · have hh := (j-i).finrank_range_add_finrank_ker
      rw [LinearMap.ker_eq_bot.mpr h,finrank_bot,add_zero,hu] at hh
      change valAt b (i-j) * M j i = _
      rw [symm b,valAt,height,hh]
    simp [hm j i h]
  have he := ht (table full) fun i j h => by simp [table,full,h]
  rw [open_action hq hu hy hs,trace_smul,smul_eq_mul,diagonal b] at he
  apply trace_test hq hu hy hs
  rw [ht T hzero,← abs_of_nonneg (show 0 ≤ size q U Y by unfold size; positivity),
    ← abs_mul,he,abs_mul,abs_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hav (abs_nonneg _)

end CondensedCrown.Shell
