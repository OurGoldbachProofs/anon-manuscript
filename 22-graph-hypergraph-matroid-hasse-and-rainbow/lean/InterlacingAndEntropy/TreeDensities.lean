module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace InterlacingAndEntropy.Density

open Finset Real

set_option genCtorIdx false in
/-- Rooted trees built by attaching a new root and identifying roots. -/
inductive Tree where
  | point
  | branch (t : Tree)
  | join (s t : Tree)

noncomputable def edges : Tree → ℕ
  | .point => 0
  | .branch t => edges t + 1
  | .join s t => edges s + edges t

variable {V : Type} [Fintype V]

def mean (f : V → ℝ) := (∑ i, f i) / Fintype.card V
def row (A : V → V → ℝ) (i : V) := ∑ j, A i j
def entropySum (a f : V → ℝ) := ∑ i, a i * log (f i)
def step (A : V → V → ℝ) (f : V → ℝ) (i : V) := ∑ j, A i j * f j

noncomputable def rooted (A : V → V → ℝ) : Tree → V → ℝ
  | .point => fun _ => 1
  | .branch t => step A (rooted A t)
  | .join s t => fun i => rooted A s i * rooted A t i

variable [Nonempty V]

theorem total_pos {a : V → ℝ} (ha : ∀ i, 0 < a i) : 0 < ∑ i, a i :=
  sum_pos (fun i _ => ha i) univ_nonempty

theorem weighted_log {a f : V → ℝ} (ha : ∀ i, 0 < a i) (hf : ∀ i, 0 < f i) :
    entropySum a f ≤ (∑ i, a i) * (log (∑ i, a i * f i) - log (∑ i, a i)) := by
  let M := ∑ i, a i
  let N := ∑ i, a i * f i
  have hm : 0 < M := total_pos ha
  have hn : 0 < N := total_pos fun i => mul_pos (ha i) (hf i)
  have h (i : V) : a i * log (f i) ≤ a i * (log N - log M) +
      (a i * f i * (M / N) - a i) := by
    have e := log_le_sub_one_of_pos (mul_pos (hf i) (div_pos hm hn))
    rw [log_mul (hf i).ne' (div_pos hm hn).ne', log_div hm.ne' hn.ne'] at e
    linarith [mul_le_mul_of_nonneg_left e (ha i).le]
  have h' := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul] at h'
  change entropySum a f ≤ M * (log N - log M) + (N * (M / N) - M) at h'
  rwa [mul_div_cancel₀ _ hn.ne', sub_self, add_zero] at h'

theorem log_compare {a f : V → ℝ} (ha : ∀ i, 0 < a i) (hf : ∀ i, 0 < f i) :
    entropySum a f - entropySum a a ≤ (∑ i, a i) * (log (mean f) - log (mean a)) := by
  have h := weighted_log ha (fun i => div_pos (hf i) (ha i))
  have hc : 0 < (Fintype.card V : ℝ) := by positivity
  unfold mean
  rw [log_div (total_pos hf).ne' hc.ne', log_div (total_pos ha).ne' hc.ne',
    sub_sub_sub_cancel_right]
  unfold entropySum at *
  simp_rw [log_div (hf _).ne' (ha _).ne', mul_sub, sum_sub_distrib,
    mul_div_cancel₀ _ (ha _).ne'] at h
  rwa [mul_sub]

theorem rooted_pos {A : V → V → ℝ} (ha : ∀ i j, 0 < A i j) (t : Tree) :
    ∀ i, 0 < rooted A t i := by
  induction t with
  | point => exact fun _ => one_pos
  | branch t ih => exact fun i => total_pos fun j => mul_pos (ha i j) (ih j)
  | join s t h k => exact fun i => mul_pos (h i) (k i)

theorem graft {A : V → V → ℝ} (ha : ∀ i j, 0 < A i j)
    (hs : ∀ i j, A i j = A j i) {f : V → ℝ} (hf : ∀ i, 0 < f i) :
    entropySum (row A) f + entropySum (row A) (row A) ≤
      entropySum (row A) (step A f) := by
  have h (i : V) : (∑ j, A i j * log (f j)) + row A i * log (row A i) ≤
      row A i * log (step A f i) := by
    apply le_sub_iff_add_le.mp
    rw [← mul_sub]
    exact weighted_log (ha i) hf
  have h' := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib, sum_comm] at h'
  have hrow (j : V) : ∑ i, A i j * log (f j) = row A j * log (f j) := by
    rw [← sum_mul, row]
    exact congrArg (· * log (f j)) (sum_congr rfl fun i _ => hs i j)
  simp_rw [hrow] at h'
  exact h'

theorem tree_log {A : V → V → ℝ} (ha : ∀ i j, 0 < A i j)
    (hs : ∀ i j, A i j = A j i) (t : Tree) :
    (edges t : ℝ) * entropySum (row A) (row A) ≤ entropySum (row A) (rooted A t) := by
  induction t with
  | point => simp [edges, rooted, entropySum]
  | branch t ih =>
    rw [edges, Nat.cast_add, Nat.cast_one, add_mul, one_mul, rooted]
    exact (add_le_add_left ih _).trans (graft ha hs (rooted_pos ha t))
  | join s t ih jh =>
    rw [edges, Nat.cast_add, add_mul]
    refine (add_le_add ih jh).trans_eq ?_
    unfold entropySum
    simp_rw [rooted, log_mul (rooted_pos ha s _).ne' (rooted_pos ha t _).ne',
      mul_add, sum_add_distrib]

theorem tree_positive {A : V → V → ℝ} (ha : ∀ i j, 0 < A i j)
    (hs : ∀ i j, A i j = A j i) (t : Tree) :
    mean (row A) ^ edges t ≤ mean (rooted A t) := by
  have hd (i : V) : 0 < row A i := total_pos (ha i)
  have hm : 0 < mean (row A) := div_pos (total_pos hd) (by positivity)
  have hf : 0 < mean (rooted A t) := div_pos (total_pos (rooted_pos ha t)) (by positivity)
  by_cases h : edges t = 0
  · have eq : rooted A t = fun _ => 1 := by
      clear hf
      induction t with
      | point => rfl
      | branch t _ => simp [edges] at h
      | join s t i j =>
        simp [edges] at h
        simp [rooted, i h.1, j h.2]
    rw [h, pow_zero, eq]
    simp [mean]
  have hl := log_compare hd (fun _ => (one_pos : (0:ℝ) < 1))
  have e : mean (fun _ : V => (1:ℝ)) = 1 := by
    simp [mean]
  rw [e, log_one, show entropySum (row A) (fun _ => 1) = 0 by simp [entropySum]] at hl
  have hq := log_compare hd (rooted_pos ha t)
  apply (log_le_log_iff (pow_pos hm _) hf).mp
  rw [log_pow]
  apply (mul_le_mul_iff_right₀ (total_pos hd)).mp
  have hn : (1:ℝ) ≤ edges t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have hle : (∑ i, row A i) * log (mean (row A)) ≤ entropySum (row A) (row A) := by
    linarith
  linarith [tree_log ha hs t, mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hn)]

omit [Nonempty V] in
theorem rooted_cont (A : V → V → ℝ) (t : Tree) (i : V) :
    Continuous (fun x : ℝ => rooted (fun j k => A j k + x) t i) := by
  induction t generalizing i with
  | point => exact continuous_const
  | branch t ih =>
    simp only [rooted, step]
    exact continuous_finsetSum _ fun j _ => (continuous_const.add continuous_id).mul (ih j)
  | join s t h k => exact (h i).mul (k i)

theorem tree {A : V → V → ℝ} (ha : ∀ i j, 0 ≤ A i j)
    (hs : ∀ i j, A i j = A j i) (t : Tree) :
    mean (row A) ^ edges t ≤ mean (rooted A t) := by
  let B (x : ℝ) (i j : V) := A i j + x
  have hc : IsClosed {x : ℝ | mean (row (B x)) ^ edges t ≤ mean (rooted (B x) t)} := by
    apply isClosed_le
    · unfold mean row B
      fun_prop
    · exact (continuous_finsetSum _ fun i _ => rooted_cont A t i).div_const _
  have h : Set.Ioi (0:ℝ) ⊆ {x : ℝ | mean (row (B x)) ^ edges t ≤ mean (rooted (B x) t)} :=
    fun x hx => tree_positive (A := B x) (fun i j => add_pos_of_nonneg_of_pos (ha i j) hx)
      (fun i j => congrArg (· + x) (hs i j)) t
  have h' := hc.closure_subset_iff.mpr h
  rw [closure_Ioi] at h'
  simpa [B] using h' (show (0:ℝ) ∈ Set.Ici 0 from le_rfl)

end InterlacingAndEntropy.Density
