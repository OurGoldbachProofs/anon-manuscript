module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import ExpandersDiscrepancyAndTucker.DiscQuantize

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace ExpandersDiscrepancyAndTucker.Disc

open Real

def reserve (m n : ℝ) := √(n * (2 + log (2*m/n)))

lemma entropy_floor {m n : ℝ} (hn : 0 < n) (hm : n ≤ m) : 1/2 ≤ log (2*m/n) := by
  have h : (2 : ℝ) ≤ 2*m/n := (le_div_iff₀ hn).mpr (by linarith)
  linarith [Real.log_two_gt_d9, log_le_log (by norm_num : (0:ℝ)<2) h]

lemma reserve_decay {m n r : ℝ} (hn : 0 < n) (hm : n ≤ m)
    (hr : 0 ≤ r) (half : 2*r ≤ n) :
    reserve m r ≤ 7/8 * reserve m n := by
  by_cases z : r = 0
  · rw [z]; simp only [reserve,zero_mul,Real.sqrt_zero]; positivity
  have hp : 0 < r := hr.lt_of_ne (Ne.symm z)
  have mp : 0 < m := hn.trans_le hm
  have l : 0 ≤ log (2*m/n) := le_trans (by norm_num) (entropy_floor hn hm)
  have le := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hn hp)) hr
  rw [mul_sub, mul_div_cancel₀ _ hp.ne', mul_one] at le
  have fact : log (2*m/r) = log (2*m/n) + log (n/r) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  unfold reserve
  rw [sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity), fact]
  exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_right half l]⟩

lemma reserve_step {m n r : ℝ} (hn : 0 < n) (hm : n ≤ m)
    (hr : 0 ≤ r) (half : 2*r ≤ n) :
    3 * √(n * (8 * log (2*m/n))) + 72 * reserve m r ≤ 72 * reserve m n := by
  have l : 0 ≤ log (2*m/n) := le_trans (by norm_num) (entropy_floor hn hm)
  have h : √(n * (8 * log (2*m/n))) ≤ 3 * reserve m n := by
    unfold reserve
    rw [sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity, by nlinarith⟩
  linarith [reserve_decay hn hm hr half]

variable {V I : Type*} [DecidableEq V] [Fintype V] [Fintype I]

/-- Each recursive call has at most half as many coordinates left.
The parameter k counts the available rounds. -/
theorem spencer_rounds (A : I → V → ℝ) (hA : ∀ i v, |A i v| ≤ 1)
    (k : ℕ) (U : Finset V) (size : U.card < 2^k) (hm : U.card ≤ Fintype.card I) :
    ∃ z : V → ℝ, (∀ v, |z v| = 1) ∧
      ∀ i, |∑ v ∈ U, z v * A i v| ≤ 72 * reserve (Fintype.card I) U.card := by
  classical
  induction k generalizing U with
  | zero =>
    rw [pow_zero] at size
    have e : U = ∅ := card_eq_zero.mp (by omega)
    exact ⟨fun _ => 1,fun _ => abs_one,fun _ => by simp [e,reserve]⟩
  | succ k ih =>
    rcases U.eq_empty_or_nonempty with h|h
    · exact ⟨fun _ => 1,fun _ => abs_one,fun _ => by simp [h,reserve]⟩
    obtain ⟨x,hx,hc,b⟩ := spencer_half U (card_pos.mpr h) hm A hA
    let R := U.filter fun v => x v = 0
    have half : 2 * R.card ≤ U.card := by
      have e := card_filter_add_card_filter_not (s := U) (fun v => x v = 0)
      change R.card + (U.filter fun v => x v ≠ 0).card = U.card at e
      omega
    rw [pow_succ] at size
    obtain ⟨y,hy,by'⟩ := ih R (by omega) (by omega)
    let z (v : V) := if x v = 0 then y v else x v
    refine ⟨z,?_,?_⟩
    · intro v
      unfold z
      split
      · exact hy _
      · next hv => exact (hx v).resolve_left (mt abs_eq_zero.mp hv)
    · intro i
      have eq : ∑ v ∈ U, z v * A i v =
          (∑ v ∈ U, x v * A i v) + ∑ v ∈ R, y v * A i v := by
        unfold R
        rw [sum_filter, ← sum_add_distrib]
        apply sum_congr rfl
        intro v _
        by_cases hv : x v = 0 <;> simp [z,hv]
      rw [eq]
      refine (abs_add_le _ _).trans ((add_le_add (b i) (by' i)).trans ?_)
      exact reserve_step (by exact_mod_cast card_pos.mpr h) (by exact_mod_cast hm)
        (Nat.cast_nonneg _) (by exact_mod_cast half)

/-- Spencer's estimate for any m-by-n real matrix with entries of modulus at most one,
for m at least n. -/
theorem spencer_matrix [Nonempty V] (hm : Fintype.card V ≤ Fintype.card I)
    (A : I → V → ℝ) (hA : ∀ i v, |A i v| ≤ 1) :
    ∃ z : V → ℝ, (∀ v, |z v| = 1) ∧ ∀ i, |∑ v, z v * A i v| ≤
      162 * √(Fintype.card V * log (2 * Fintype.card I / Fintype.card V)) := by
  obtain ⟨z,hz,b⟩ := spencer_rounds A hA ((Fintype.card V).log2+1) univ
    (by rw [card_univ]; exact Nat.lt_log2_self) (by simpa)
  refine ⟨z,hz,fun i => (b i).trans ?_⟩
  rw [card_univ]
  set n := (Fintype.card V : ℝ)
  set m := (Fintype.card I : ℝ)
  have hn : 0 < n := by unfold n; positivity
  have l := entropy_floor hn (show n ≤ m by unfold n m; exact_mod_cast hm)
  have hl : 0 ≤ log (2*m/n) := by linarith
  have e : reserve m n ≤ 9/4 * √(n * log (2*m/n)) := by
    unfold reserve
    rw [sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_left l hn.le]⟩
  linarith

theorem spencer_half_sets [Nonempty V] (hm : Fintype.card V ≤ Fintype.card I)
    (F : I → Finset V) :
    ∃ z : V → ℝ, (∀ v, |z v| = 0 ∨ |z v| = 1) ∧
      Fintype.card V ≤ 2 * (univ.filter fun v => z v ≠ 0).card ∧
      ∀ i, |∑ v ∈ F i, z v| ≤
        3 * √(Fintype.card V * (8 * log (2 * Fintype.card I / Fintype.card V))) := by
  obtain ⟨z,hz,hc,b⟩ := spencer_half (univ : Finset V) (by rw [card_univ]; exact Fintype.card_pos)
    (by simpa using hm : (univ : Finset V).card ≤ Fintype.card I)
    (fun i v => if v ∈ F i then 1 else 0) (by intros i v; split <;> norm_num)
  exact ⟨z,hz,by simpa using hc,fun i => by simpa using b i⟩

theorem spencer_sets [Nonempty V] (hm : Fintype.card V ≤ Fintype.card I)
    (F : I → Finset V) :
    ∃ z : V → ℝ, (∀ v, |z v| = 1) ∧ ∀ i, |∑ v ∈ F i, z v| ≤
      162 * √(Fintype.card V * log (2 * Fintype.card I / Fintype.card V)) := by
  obtain ⟨z,hz,b⟩ := spencer_matrix hm (fun i v => if v ∈ F i then 1 else 0)
    (by intros i v; split <;> norm_num)
  exact ⟨z,hz,fun i => by simpa using b i⟩

theorem spencer_square (h : Fintype.card V = Fintype.card I) (F : I → Finset V) :
    ∃ z : V → ℝ, (∀ v, |z v| = 1) ∧ ∀ i, |∑ v ∈ F i, z v| ≤ 125 * √(Fintype.card V) := by
  obtain ⟨z,hz,b⟩ := spencer_rounds (fun i v => if v ∈ F i then 1 else 0)
    (by intros i v; split <;> norm_num) ((Fintype.card V).log2+1) univ
    (by rw [card_univ]; exact Nat.lt_log2_self) (by simp [h])
  refine ⟨z,hz,fun i => ?_⟩
  have eq : |∑ v ∈ F i, z v| ≤ 72 * reserve (Fintype.card V) (Fintype.card V) := by
    simpa [h] using b i
  refine eq.trans ?_
  set n := (Fintype.card V : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  rcases hn.eq_or_lt with he|hp
  · simp [← he,reserve]
  have c : reserve n n ≤ (125/72) * √n := by
    unfold reserve
    rw [mul_div_cancel_right₀ _ hp.ne',sqrt_le_iff,mul_pow,Real.sq_sqrt hn]
    exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hn]⟩
  linarith

end ExpandersDiscrepancyAndTucker.Disc
