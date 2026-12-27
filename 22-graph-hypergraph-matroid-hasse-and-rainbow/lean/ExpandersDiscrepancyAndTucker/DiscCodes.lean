module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace ExpandersDiscrepancyAndTucker.Disc

open Real

/-- Unnormalised code mass for one signed integer. -/
def mass (a : ℝ) (k : ℤ) := exp (-(a * |(k : ℝ)|))

lemma mass_shift {a : ℝ} {N : ℤ} (S : Finset ℤ) (f : ℤ → ℤ) (hinj : Function.Injective f)
    (hs : ∀ k ∈ S, f k ∈ Icc (-N) N) (he : ∀ k ∈ S, |(k : ℝ)| = |(f k : ℝ)| + 1) :
    ∑ k ∈ S, mass a k ≤ exp (-a) * ∑ k ∈ Icc (-N) N, mass a k := by
  calc
    _ = exp (-a) * ∑ k ∈ S.image f, mass a k := by
      rw [sum_image hinj.injOn, mul_sum]
      apply sum_congr rfl
      intro k hk
      unfold mass
      rw [← exp_add, he k hk]; ring_nf
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
        (fun _ _ _ => (exp_pos _).le)) (exp_pos _).le
      exact image_subset_iff.mpr hs

lemma mass_bound {a : ℝ} (ha : exp (-a) ≤ 1/4) {N : ℤ} (hN : 0 ≤ N) :
    ∑ k ∈ Icc (-N) N, mass a k ≤ exp (4 * exp (-a)) := by
  let S := Icc (-N) N
  let T := S.erase 0
  let M := ∑ k ∈ S, mass a k
  have hp : ∑ k ∈ T with 0 < k, mass a k ≤ exp (-a) * M := by
    apply mass_shift _ (fun k => k - 1) (by intros i j e; dsimp at e; omega)
    · intro k hk
      simp [T,S] at hk
      simp only [mem_Icc]
      omega
    · intro k hk
      have b := (mem_filter.mp hk).2
      have c : 0 ≤ (k : ℝ) - 1 := by exact_mod_cast (sub_nonneg.mpr (show 1 ≤ k by omega))
      push_cast
      rw [abs_of_nonneg c, abs_of_nonneg (by linarith : 0 ≤ (k : ℝ))]; ring
  have hm : ∑ k ∈ T with ¬ 0 < k, mass a k ≤ exp (-a) * M := by
    apply mass_shift _ (fun k => k + 1) (by intros i j e; dsimp at e; omega)
    · intro k hk
      simp [T,S] at hk
      simp only [mem_Icc]
      omega
    · intro k hk
      simp [T,S] at hk
      have c : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast (show k + 1 ≤ 0 by omega)
      push_cast
      rw [abs_of_nonpos c, abs_of_nonpos (by linarith : (k : ℝ) ≤ 0)]; ring
  have both := add_le_add hp hm
  rw [sum_filter_add_sum_filter_not] at both
  have b : M - 1 ≤ exp (-a) * M + exp (-a) * M := by
    have h0 : (0 : ℤ) ∈ S := mem_Icc.mpr ⟨by omega,hN⟩
    unfold T at both
    rw [sum_erase_eq_sub h0, show mass a 0 = 1 by simp [mass]] at both
    exact both
  have nn : 0 ≤ M := sum_nonneg fun _ _ => (exp_pos _).le
  have m : M ≤ 2 := by nlinarith
  apply le_trans _ (add_one_le_exp _)
  change M ≤ _
  nlinarith [exp_pos (-a)]

variable {X I : Type*} [Fintype X] [Fintype I]

def cost (a : ℝ) (k : I → ℤ) := ∑ i, a * |(k i : ℝ)|

omit [Fintype X] in
lemma code_total (T : Finset (I → ℤ)) {a : ℝ} (ha : exp (-a) ≤ 1/4) :
    ∑ k ∈ T, exp (-cost a k) ≤ exp (Fintype.card I * (4 * exp (-a))) := by
  classical
  let N : ℤ := ∑ k ∈ T, ∑ i, |k i|
  have hN : 0 ≤ N := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hs : T ⊆ Fintype.piFinset (fun _ => Icc (-N) N) := by
    intro k hk
    apply Fintype.mem_piFinset.mpr
    intro i
    rw [mem_Icc, ← abs_le]
    exact (single_le_sum (f := fun i => |k i|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
      (single_le_sum (f := fun k : I → ℤ => ∑ i, |k i|) (fun _ _ =>
        sum_nonneg fun _ _ => abs_nonneg _) hk)
  calc
    _ ≤ ∑ k ∈ Fintype.piFinset (fun _ : I => Icc (-N) N), exp (-cost a k) :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => (exp_pos _).le
    _ = ∏ _i : I, ∑ k ∈ Icc (-N) N, mass a k := by
      simpa only [cost, ← sum_neg_distrib, exp_sum, mass] using
        sum_prod_piFinset (Icc (-N) N) (fun (_ : I) k => mass a k)
    _ ≤ ∏ _i : I, exp (4 * exp (-a)) := prod_le_prod₀
      (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le) fun _ _ => mass_bound ha hN
    _ = _ := by simp [Real.exp_nat_mul]

/-- A weighted pigeonhole principle. The cost paid for each integer
coordinate is bounded in expectation, without assuming independence. -/
theorem dense_code [Nonempty X] (code : X → I → ℤ) {a n : ℝ}
    (hn : 0 < n) (ha : exp (-a) ≤ 1/4)
    (budget : (Fintype.card I : ℝ) * exp (-a) ≤ n / 128)
    (cheap : ∀ i, ∑ x, a * |(code x i : ℝ)| ≤ Fintype.card X * (2 * exp (-a))) :
    ∃ k : I → ℤ, Fintype.card X * exp (-n / 8) <
      ((univ.filter fun x => code x = k).card : ℝ) := by
  classical
  by_contra! bad
  let T := univ.image code
  have spend : ∑ x, cost a (code x) ≤ Fintype.card X * (n/16) := by
    unfold cost
    rw [sum_comm]
    calc
      _ ≤ ∑ _ : I, (Fintype.card X : ℝ) * (2 * exp (-a)) := sum_le_sum fun i _ => cheap i
      _ = (Fintype.card X : ℝ) * (2 * (Fintype.card I * exp (-a))) := by simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have lower : (Fintype.card X : ℝ) ≤ ∑ x, exp (n/16 + -cost a (code x)) := by
    calc
      _ ≤ ∑ x, (n/16 + -cost a (code x) + 1) := by
        simp only [sum_add_distrib, sum_neg_distrib, sum_const, nsmul_eq_mul, card_univ]
        linarith
      _ ≤ _ := sum_le_sum fun _ _ => add_one_le_exp _
  have upper : ∑ x, exp (-cost a (code x)) ≤
      (Fintype.card X : ℝ) * exp (-n/8) * exp (Fintype.card I * (4 * exp (-a))) := by
    rw [← sum_fiberwise_of_maps_to (t := T) (g := code)
      (fun x hx => mem_image_of_mem _ hx)]
    calc
      _ ≤ ∑ k ∈ T, Fintype.card X * exp (-n/8) * exp (-cost a k) := by
        apply sum_le_sum
        intro k _
        calc
          _ = ∑ _x ∈ univ.filter (fun x => code x = k), exp (-cost a k) :=
            sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
          _ ≤ _ := by
            rw [sum_const,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (bad k) (exp_pos _).le
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (code_total T ha) (by positivity)
  simp_rw [exp_add (n/16), ← mul_sum] at lower
  have h := lower.trans (mul_le_mul_of_nonneg_left upper (exp_pos _).le)
  rw [mul_assoc (Fintype.card X : ℝ), mul_left_comm, ← exp_add, ← exp_add] at h
  have h' := le_of_mul_le_mul_left (show (Fintype.card X : ℝ) * 1 ≤ _ by
    simpa only [mul_one] using h) (by positivity : 0 < (Fintype.card X : ℝ))
  rw [Real.one_le_exp_iff] at h'
  linarith

end ExpandersDiscrepancyAndTucker.Disc
