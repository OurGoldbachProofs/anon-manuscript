module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty
noncomputable section

open Filter Topology

open IsUltrametricDist

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- Terms on the closed disk tend to zero, even after any fixed shift. -/
theorem diskSummable {a : ℕ → K} (ha : Tendsto a atTop (𝓝 0))
    {x : K} (hx : ‖x‖ ≤ 1) (n : ℕ) :
    Summable (fun k : ℕ ↦ a (k + n) * x ^ k) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    Nat.cofinite_eq_atTop, NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [NormedAddGroup.tendsto_nhds_zero.mp
    (ha.comp (tendsto_add_atTop_nat n)) ε hε] with k hk
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans_lt hk

omit [CompleteSpace K] in
/-- Open balls in the field are also closed. This preserves *strict*
coefficient estimates on passing to a limit. -/
theorem diskTsum_lt {f : ℕ → K} (hf : Summable f) {H : ℝ} (hH : 0 < H)
    (hl : ∀ k, ‖f k‖ < H) : ‖∑' k, f k‖ < H := by
  suffices (∑' k, f k) ∈ Metric.ball (0 : K) H by
    simpa only [Metric.mem_ball, dist_zero_right] using this
  apply (isClosed_ball (0 : K) H).mem_of_tendsto hf.hasSum
  apply Eventually.of_forall
  intro s
  rw [Metric.mem_ball, dist_zero_right]
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (norm_add_le_max _ _).trans_lt (max_lt (hl i) ih)

/-- The residual series at index zero evaluates the original series.
Starting at index one gives the quotient by a linear factor at a zero. -/
def residual (a : ℕ → K) (z : K) (n : ℕ) : K := ∑' k : ℕ, a (k + n) * z ^ k

theorem residual_lt {a : ℕ → K} (ha : Tendsto a atTop (𝓝 0))
    {z : K} (hz : ‖z‖ ≤ 1) {n : ℕ} {H : ℝ} (hH : 0 < H)
    (ht : ∀ i ≥ n, ‖a i‖ < H) : ‖residual a z n‖ < H := by
  refine diskTsum_lt (diskSummable ha hz n) hH fun k ↦ ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans_lt
    (ht (k + n) (Nat.le_add_left n k))

theorem residual_null {a : ℕ → K} (ha : Tendsto a atTop (𝓝 0))
    {z : K} (hz : ‖z‖ ≤ 1) : Tendsto (residual a z) atTop (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero] at *
  intro ε hε
  obtain ⟨n, hn⟩ := eventually_atTop.1 (ha ε hε)
  exact eventually_atTop.2 ⟨n, fun _ hi ↦ residual_lt
    (NormedAddGroup.tendsto_nhds_zero.mpr ha) hz hε (fun _ hj ↦ hn _ (hi.trans hj))⟩

theorem residual_step {a : ℕ → K} (ha : Tendsto a atTop (𝓝 0))
    {z : K} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    a n = residual a z n - z * residual a z (n + 1) := by
  rw [eq_sub_iff_add_eq, residual, residual, (diskSummable ha hz n).tsum_eq_zero_add,
    Nat.zero_add, pow_zero, mul_one, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro k
  rw [show k + 1 + n = k + (n + 1) by omega, pow_succ]
  ring

theorem residual_eval {a : ℕ → K} (ha : Tendsto a atTop (𝓝 0))
    {z : K} (hz : ‖z‖ ≤ 1) {x : K} (hx : ‖x‖ ≤ 1) :
    (∑' k : ℕ, a k * x ^ k) = residual a z 0 +
      (x - z) * ∑' k : ℕ, residual a z (k + 1) * x ^ k := by
  have hb := residual_null ha hz
  have h₀ : Summable (fun k : ℕ ↦ residual a z k * x ^ k) := diskSummable hb hx 0
  have h₁ := diskSummable hb hx 1
  calc
    _ = ∑' k : ℕ, (residual a z k * x ^ k - z * (residual a z (k + 1) * x ^ k)) := by
      apply tsum_congr
      intro k
      rw [residual_step ha hz k, sub_mul, mul_assoc]
    _ = _ := by
      rw [h₀.tsum_sub (h₁.mul_left z), h₀.tsum_eq_zero_add, pow_zero, mul_one, tsum_mul_left]
      simp only [pow_succ, ← mul_assoc, tsum_mul_right]
      ring

/-- Strassmann's bound for distinct zeros. One coefficient reaches H,
and no coefficient past index N reaches H. This permits ties up to N. -/
theorem strassmannDisk {a : ℕ → K} (ha : Tendsto a atTop (𝓝 0))
    {N : ℕ} {H : ℝ} (hH : 0 < H) (hw : ∃ i, H ≤ ‖a i‖)
    (ht : ∀ i > N, ‖a i‖ < H) (S : Finset K)
    (hs : ∀ x ∈ S, ‖x‖ ≤ 1 ∧ (∑' k : ℕ, a k * x ^ k) = 0) : S.card ≤ N := by
  classical
  induction S using Finset.induction_on generalizing a N with
  | empty => simp
  | @insert z S hzS ih =>
    obtain ⟨hz, hroot⟩ := hs z (Finset.mem_insert_self _ _)
    have hzero : residual a z 0 = 0 := hroot
    have hbig : ∃ j, H ≤ ‖residual a z (j + 1)‖ := by
      by_contra! h
      obtain ⟨i, hi⟩ := hw
      have hsmall : ‖residual a z i‖ < H := by
        cases i with
        | zero => rwa [hzero, norm_zero]
        | succ j => exact h j
      rw [residual_step ha hz i, sub_eq_add_neg] at hi
      refine (not_lt_of_ge hi) ((norm_add_le_max _ _).trans_lt (max_lt hsmall ?_))
      rw [norm_neg, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans_lt (h i)
    obtain ⟨j, hj⟩ := hbig
    have htail : ∀ i ≥ N, ‖residual a z (i + 1)‖ < H := by
      intro i hi
      exact residual_lt ha hz hH fun k hk ↦ ht k (by omega)
    have hjN : j < N := lt_of_not_ge fun h ↦ (htail j h).not_ge hj
    have hq : Tendsto (fun i : ℕ ↦ residual a z (i + 1)) atTop (𝓝 0) :=
      (residual_null ha hz).comp (tendsto_add_atTop_nat 1)
    have hcard : S.card ≤ N - 1 := by
      apply ih hq ⟨j, hj⟩ (fun i hi ↦ htail i (by omega))
      intro x hxS
      obtain ⟨hx, hx0⟩ := hs x (Finset.mem_insert_of_mem hxS)
      rw [residual_eval ha hz hx, hzero, zero_add] at hx0
      have hne : x ≠ z := fun e ↦ hzS (e ▸ hxS)
      exact ⟨hx, (mul_eq_zero.mp hx0).resolve_left (sub_ne_zero.mpr hne)⟩
    rw [Finset.card_insert_of_notMem hzS]
    omega

#print axioms diskSummable
#print axioms diskTsum_lt
#print axioms residual_lt
#print axioms residual_null
#print axioms residual_step
#print axioms residual_eval
#print axioms strassmannDisk

end
end EffectiveMordellLangAndChabauty
