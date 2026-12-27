module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Fintype.Pi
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
variable {V : Type*} [DecidableEq V] [Fintype V]
abbrev Signs (V : Type*) := V → Bool

def opposite (x : Signs V) : Signs V := fun v => !(x v)

def toggle (i : V) (x : Signs V) : Signs V := fun v => if v = i then !(x v) else x v

omit [Fintype V] in
lemma toggle_invol (i : V) : Function.Involutive (toggle i) := by
  intro x
  ext v
  by_cases h : v = i <;> simp [toggle,h]

omit [Fintype V] in
lemma toggle_comm (i j : V) (x : Signs V) : toggle i (toggle j x) = toggle j (toggle i x) := by
  ext v
  unfold toggle
  split_ifs <;> simp

omit [Fintype V] in
lemma toggle_opp (i : V) (x : Signs V) : toggle i (opposite x) = opposite (toggle i x) := by
  ext v
  by_cases h : v = i <;> simp [toggle, opposite,h]

lemma opposite_bit {x y : Bool} (h : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp_all

lemma cosh_step {a b t : ℝ} (hl : |a - b| ≤ 2 * t) :
    (exp a + exp b) / 2 ≤ exp (t ^ 2 / 2) * exp ((a + b) / 2) := by
  have h : ((a - b) / 2) ^ 2 ≤ t ^ 2 := by
    rw [div_pow, ← sq_abs (a-b)]
    nlinarith [abs_nonneg (a-b)]
  calc
    _ = cosh ((a - b) / 2) * exp ((a + b) / 2) := by
      rw [cosh_eq, div_mul_eq_mul_div, add_mul, ← exp_add, ← exp_add]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((cosh_le_exp_half_sq _).trans (exp_le_exp.mpr (by linarith))) (exp_pos _).le

def averageBit (i : V) (f : Signs V → ℝ) (x : Signs V) := (f x + f (toggle i x)) / 2

omit [Fintype V] in
lemma averageBit_supp {i : V} {U : Finset V} (hi : i ∉ U) {f : Signs V → ℝ}
    (supp : ∀ x y, (∀ j ∈ insert i U, x j = y j) → f x = f y)
    (x y : Signs V) (h : ∀ j ∈ U, x j = y j) :
    averageBit i f x = averageBit i f y := by
  unfold averageBit
  by_cases hb : x i = y i
  · rw [supp x y (by simpa [hb] using h)]
    have e : f (toggle i x) = f (toggle i y) := by
      apply supp
      intro j hj
      by_cases hj' : j = i
      · simp [toggle,hj',hb]
      simp [toggle,hj',h j ((mem_insert.mp hj).resolve_left hj')]
    rw [e]
  · rw [add_comm (f y)]
    congr 2
    · apply supp
      intro j hj
      rcases mem_insert.mp hj with rfl | hu
      · simpa [toggle] using opposite_bit hb
      · have hne : j ≠ i := by grind
        simp [toggle,hne,h j hu]
    · apply supp
      intro j hj
      rcases mem_insert.mp hj with rfl | hu
      · simpa [toggle] using (opposite_bit (Ne.symm hb)).symm
      · have hne : j ≠ i := by grind
        simp [toggle,hne,h j hu]

/-- Exponential moment by averaging over one coordinate at a time.
Oddness centers the function without a separate shift. -/
theorem cube_moment (U : Finset V) (t : ℝ) (f : Signs V → ℝ)
    (odd : ∀ x, f (opposite x) = -f x)
    (supp : ∀ x y, (∀ i ∈ U, x i = y i) → f x = f y)
    (lip : ∀ i x, |f x - f (toggle i x)| ≤ 2 * t) :
    ∑ x, exp (f x) ≤ Fintype.card (Signs V) * exp (U.card * t ^ 2 / 2) := by
  induction U using Finset.induction_on generalizing f with
  | empty =>
    have zero (x : Signs V) : f x = 0 := by
      linarith [supp x (opposite x) (by simp), odd x]
    simp [zero]
  | @insert i U hi ih =>
    let g (x : Signs V) := (f x + f (toggle i x)) / 2
    have ho (x : Signs V) : g (opposite x) = -g x := by
      simp only [g, toggle_opp, odd]; ring
    have hs (x y : Signs V) (h : ∀ j ∈ U, x j = y j) : g x = g y :=
      averageBit_supp hi supp x y h
    have hl (j : V) (x : Signs V) : |g x - g (toggle j x)| ≤ 2 * t := by
      unfold g
      rw [toggle_comm i j, abs_le]
      constructor <;> linarith [(abs_le.mp (lip j x)).1, (abs_le.mp (lip j x)).2,
        (abs_le.mp (lip j (toggle i x))).1, (abs_le.mp (lip j (toggle i x))).2]
    have hsum : ∑ x, exp (f (toggle i x)) = ∑ x, exp (f x) :=
      Equiv.sum_comp ((toggle_invol i).toPerm _) (fun x => exp (f x))
    calc
      _ = ∑ x, (exp (f x) + exp (f (toggle i x))) / 2 := by
        rw [← sum_div, sum_add_distrib, hsum]; ring
      _ ≤ ∑ x, exp (t ^ 2 / 2) * exp (g x) := sum_le_sum fun x _ => cosh_step (lip i x)
      _ = exp (t ^ 2 / 2) * ∑ x, exp (g x) := (mul_sum _ _ _).symm
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left (ih g ho hs hl) (exp_pos _).le).trans
        rw [card_insert_of_notMem hi, Nat.cast_add,Nat.cast_one, mul_left_comm,
          ← exp_add, show t ^ 2 / 2 + U.card * t ^ 2 / 2 =
          (U.card + 1 : ℝ) * t ^ 2 / 2 by ring]

def bit (b : Bool) : ℝ := if b then 1 else -1

lemma bit_abs (b : Bool) : |bit b| = 1 := by cases b <;> norm_num [bit]

def score (U : Finset V) (c : V → ℝ) (x : Signs V) := ∑ i ∈ U, bit (x i) * c i

omit [Fintype V] [DecidableEq V] in
lemma score_odd (U : Finset V) (c : V → ℝ) (x : Signs V) :
    score U c (opposite x) = -score U c x := by
  have flip (i : V) : bit (opposite x i) = -bit (x i) := by
    simp only [opposite]; cases x i <;> norm_num [bit]
  simp [score,flip]

omit [Fintype V] [DecidableEq V] in
lemma score_supp (U : Finset V) (c : V → ℝ) {x y : Signs V} (h : ∀ i ∈ U, x i = y i) :
    score U c x = score U c y := sum_congr rfl (fun i hi => by rw [h i hi])

omit [Fintype V] in
lemma score_lip (U : Finset V) {c : V → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ∀ i, |c i| ≤ t) (j : V) (x : Signs V) :
    |score U c x - score U c (toggle j x)| ≤ 2 * t := by
  by_cases hj : j ∈ U
  · have he : score (U.erase j) c x = score (U.erase j) c (toggle j x) :=
      score_supp _ _ fun i hi => by simp [toggle, (mem_erase.mp hi).1]
    unfold score at he ⊢
    rw [← sum_erase_add _ _ hj, ← sum_erase_add U (fun i => bit (toggle j x i) * c i) hj,
        he, add_sub_add_left_eq_sub]
    exact (abs_sub _ _).trans (by simp only [abs_mul,bit_abs,one_mul]; linarith [hc j])
  · rw [score_supp U c (x := x) (y := toggle j x)
      (fun i hi => by simp [toggle, show i ≠ j by grind]), sub_self, abs_zero]
    positivity

def corr (U : Finset V) (x y : Signs V) := score U (fun i => bit (y i)) x

omit [Fintype V] [DecidableEq V] in
lemma corr_card (U : Finset V) (x y : Signs V) :
    corr U x y = (U.card : ℝ) - 2 * (U.filter fun i => x i ≠ y i).card := by
  calc
    _ = ∑ i ∈ U, ((1 : ℝ) - 2 * (if x i ≠ y i then 1 else 0)) := by
      apply sum_congr rfl
      intro i _
      change bit (x i) * bit (y i) = _
      cases x i <;> cases y i <;> norm_num [bit]
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, sum_boole]; simp

/-- A set with diameter strictly below half the active dimension has
exponentially small density. The potential compares opposite correlations. -/
theorem cube_diameter (U : Finset V) (A : Finset (Signs V))
    (small : ∀ x ∈ A, ∀ y ∈ A, 0 < corr U x y) :
    (A.card : ℝ) ≤ Fintype.card (Signs V) * exp (-(U.card : ℝ) / 8) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp only [card_empty, Nat.cast_zero]; positivity
  let s (x : Signs V) := A.sup' hA (corr U x)
  let f (x : Signs V) := (s x - s (opposite x)) / 4
  have ho (x : Signs V) : f (opposite x) = - f x := by
    have e : opposite (opposite x) = x := by ext; simp [opposite]
    unfold f; rw [e]; ring
  have hs {x y : Signs V} (h : ∀ i ∈ U, x i = y i) : s x = s y := by
    have e : corr U x = corr U y := funext fun _ => score_supp U _ h
    unfold s; rw [e]
  have fs (x y : Signs V) (h : ∀ i ∈ U, x i = y i) : f x = f y := by
    unfold f
    rw [hs h, hs (x := opposite x) (y := opposite y) (fun i hi => by simp [opposite,h i hi])]
  have sl (i : V) (x : Signs V) : s x ≤ s (toggle i x) + 2 := by
    apply sup'_le
    intro y hy
    have e : |corr U x y - corr U (toggle i x) y| ≤ 2 * 1 :=
      score_lip U zero_le_one (fun j => (bit_abs (y j)).le) i x
    have b : corr U (toggle i x) y ≤ s (toggle i x) := le_sup' _ hy
    linarith [(abs_le.mp e).2]
  have sr (i : V) (x : Signs V) : s (toggle i x) ≤ s x + 2 := by
    simpa only [toggle_invol i x] using sl i (toggle i x)
  have fl (i : V) (x : Signs V) : |f x - f (toggle i x)| ≤ 2 * (1 / 2) := by
    unfold f
    rw [← toggle_opp,abs_le]
    constructor <;> linarith [sl i x, sr i x, sl i (opposite x), sr i (opposite x)]
  have big (x : Signs V) (hx : x ∈ A) : (U.card : ℝ) / 4 ≤ f x := by
    have e : corr U x x ≤ s x := le_sup' _ hx
    simp [corr_card] at e
    have neg : s (opposite x) ≤ 0 := by
      apply sup'_le
      intro y hy
      rw [corr, score_odd]
      exact neg_nonpos.mpr (small x hx y hy).le
    unfold f
    linarith
  have b : (A.card : ℝ) * exp (U.card / 4) ≤
      Fintype.card (Signs V) * exp (U.card * (1 / 2) ^ 2 / 2) := by
    calc
      _ = ∑ _ ∈ A, exp (U.card / 4) := by simp
      _ ≤ ∑ x ∈ A, exp (f x) := sum_le_sum fun x hx => exp_le_exp.mpr (big x hx)
      _ ≤ ∑ x, exp (f x) := sum_le_sum_of_subset_of_nonneg (subset_univ A)
        (fun _ _ _ => (exp_pos _).le)
      _ ≤ _ := cube_moment U _ f ho fs fl
  apply le_of_mul_le_mul_right _ (exp_pos (U.card / 4))
  rw [mul_assoc (Fintype.card (Signs V) : ℝ), ← exp_add,
    show -(U.card : ℝ) / 8 + U.card / 4 = U.card * (1 / 2 : ℝ) ^ 2 / 2 by ring]
  exact b

end ExpandersDiscrepancyAndTucker.Disc
