module
public import ExpandersDiscrepancyAndTucker.DiscCodes
public import ExpandersDiscrepancyAndTucker.DiscCubeBounds

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace ExpandersDiscrepancyAndTucker.Disc

open Real

def binIndex (a u : ℝ) : ℤ := ⌊u / (6*a) + 1/2⌋

lemma index_accuracy {a : ℝ} (ha : 0 < a) (u : ℝ) :
    |u - 6*a*binIndex a u| ≤ 3*a := by
  let k : ℝ := binIndex a u
  have h₁ : k ≤ u / (6*a) + 1/2 := Int.floor_le _
  have h₂ : u / (6*a) + 1/2 < k + 1 := Int.lt_floor_add_one _
  have h₃ := (le_div_iff₀ (show 0 < 6*a by positivity)).mp
    (show k - 1/2 ≤ u/(6*a) by linarith)
  have h₄ := (div_le_iff₀ (show 0 < 6*a by positivity)).mp
    (show u/(6*a) ≤ k + 1/2 by linarith)
  change |u - 6*a*k| ≤ _
  rw [abs_le]
  constructor <;> linarith

lemma index_cost {a : ℝ} (ha : 0 < a) (u : ℝ) :
    a * |(binIndex a u : ℝ)| ≤ exp (-(2*a)) * (exp u + exp (-u)) := by
  by_cases hk : binIndex a u = 0
  · rw [hk,Int.cast_zero,abs_zero,mul_zero]; positivity
  have hk' : (1 : ℝ) ≤ |(binIndex a u : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |binIndex a u| by have := abs_pos.mpr hk; omega)
  have h₁ : 6*a * |(binIndex a u : ℝ)| ≤ |u| + 3*a := by
    rw [← abs_of_pos (show 0 < 6*a by positivity), ← abs_mul]
    simpa only [sub_sub_cancel] using
      (abs_sub u (u - 6*a*binIndex a u)).trans (add_le_add le_rfl (index_accuracy ha u))
  calc
    _ ≤ -(2*a) + |u| + 1 := by nlinarith
    _ ≤ exp (-(2*a) + |u|) := add_one_le_exp _
    _ ≤ _ := by
      rw [exp_add]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      rcases le_total 0 u with h|h
      · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (exp_pos _).le
      · rw [abs_of_nonpos h]; exact le_add_of_nonneg_left (exp_pos _).le

lemma rate_budget {m n : ℝ} (hn : 0 < n) (hm : n ≤ m) :
    0 < 8 * log (2*m/n) ∧ exp (-(8 * log (2*m/n))) ≤ 1/4 ∧
      m * exp (-(8 * log (2*m/n))) ≤ n/128 := by
  have big : 2 ≤ 2*m/n := (le_div_iff₀ hn).mpr (by linarith)
  have pos := log_pos (show 1 < 2*m/n by linarith)
  have e : exp (8 * log (2*m/n)) = (2*m/n)^8 := by
    rw [show (8:ℝ) = ((8:ℕ) : ℝ) by norm_num, exp_nat_mul,
      exp_log (show 0 < 2*m/n by linarith)]
  have b : (2:ℝ)^7 ≤ (2*m/n)^7 := pow_le_pow_left₀ (by norm_num) big _
  have hp : 0 < (2*m/n)^8 := pow_pos (by linarith) _
  have c : 128 * (2*m/n) ≤ (2*m/n)^8 := by
    rw [show (2*m/n)^8 = (2*m/n)^7 * (2*m/n) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num at b; exact b) (by linarith)
  rw [exp_neg, e]
  refine ⟨by positivity, (inv_le_iff_one_le_mul₀ hp).mpr (by linarith), ?_⟩
  rw [← div_eq_mul_inv, div_le_iff₀ hp]
  have hn' := mul_le_mul_of_nonneg_right c hn.le
  rw [mul_assoc, div_mul_cancel₀ _ hn.ne'] at hn'
  linarith

variable {V I : Type*} [DecidableEq V] [Fintype V] [Fintype I]

theorem cheap_index (U : Finset V) {t a : ℝ} (ht : 0 ≤ t)
    (ha : 0 < a) (scale : (U.card : ℝ) * t^2 = a)
    (c : V → ℝ) (hc : ∀ i, |c i| ≤ t) :
    ∑ x, a * |(binIndex a (score U c x) : ℝ)| ≤ Fintype.card (Signs V) * (2 * exp (-a)) := by
  have b := cube_moment U t (score U c) (score_odd _ _)
    (fun _ _ h => score_supp _ _ h) (score_lip U ht hc)
  rw [scale] at b
  have opp : ∑ x, exp (-score U c x) = ∑ x, exp (score U c x) := by
    simp_rw [← score_odd]
    have inv : Function.Involutive (opposite (V := V)) := by
      intro x; ext; simp [opposite]
    exact Equiv.sum_comp (inv.toPerm _) (fun x => exp (score U c x))
  apply (sum_le_sum (s := univ) (fun x _ => index_cost ha (score U c x))).trans
  rw [← mul_sum, sum_add_distrib, opp]
  calc
    _ ≤ exp (-(2*a)) * (Fintype.card (Signs V) * exp (a / 2) +
        Fintype.card (Signs V) * exp (a / 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add b b) (exp_pos _).le
    _ = Fintype.card (Signs V) * (2 * exp (-(2*a) + a/2)) := by rw [exp_add]; ring
    _ ≤ _ := by gcongr; linarith

theorem separated_pair (U : Finset V) (code : Signs V → I → ℤ) {a : ℝ}
    (hn : 0 < U.card) (ha : exp (-a) ≤ 1/4)
    (budget : (Fintype.card I : ℝ) * exp (-a) ≤ U.card / 128)
    (cheap : ∀ i, ∑ x, a * |(code x i : ℝ)| ≤ Fintype.card (Signs V) * (2 * exp (-a))) :
    ∃ x y, code x = code y ∧ U.card ≤ 2 * (U.filter fun i => x i ≠ y i).card := by
  classical
  obtain ⟨k,hk⟩ := dense_code code (n := U.card) (by positivity) ha budget cheap
  by_contra! h
  apply hk.not_ge
  apply cube_diameter
  intro x hx y hy
  have e := h x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  rw [corr_card, sub_pos]
  exact_mod_cast e

omit [Fintype V] [DecidableEq V] in
lemma diff_bit (x y : Signs V) (i : V) :
    |(bit (x i) - bit (y i)) / 2| = 0 ∨ |(bit (x i) - bit (y i)) / 2| = 1 := by
  cases x i <;> cases y i <;> norm_num [bit]

omit [Fintype V] [DecidableEq V] in
lemma index_agree (U : Finset V) (c : V → ℝ) (x y : Signs V) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (scale : (U.card : ℝ) * t ^ 2 = a)
    (h : binIndex a (score U (fun i => t * c i) x) =
         binIndex a (score U (fun i => t * c i) y)) :
    |∑ i ∈ U, (bit (x i) - bit (y i)) / 2 * c i| ≤ 3 * √(U.card * a) := by
  let r := score U (fun i => t * c i) x
  let s := score U (fun i => t * c i) y
  have e : binIndex a r = binIndex a s := h
  have b : |r - s| ≤ 6*a := by
    have b₁ := index_accuracy ha r
    rw [e] at b₁
    have b₂ := index_accuracy ha s
    rw [abs_le] at b₁ b₂ ⊢
    constructor <;> linarith
  have b' : 2*t * (∑ i ∈ U, (bit (x i) - bit (y i)) / 2 * c i) = r - s := by
    unfold r s score
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have sqrt_eq : √(U.card * a) = U.card * t := by
    rw [← scale, show (U.card : ℝ) * (U.card * t^2) = (U.card * t)^2 by ring]
    exact Real.sqrt_sq (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
  rw [← abs_of_pos (show 0 < 2*t by positivity), ← abs_mul, b', abs_of_pos
    (show 0 < 2*t by positivity), sqrt_eq]
  nlinarith

/-- A half coloring for arbitrary real rows bounded coordinatewise by one.
Only the coordinates in U are used in the sums and counted in the support. -/
theorem spencer_half (U : Finset V) (hn : 0 < U.card) (hm : U.card ≤ Fintype.card I)
    (A : I → V → ℝ) (hA : ∀ i v, |A i v| ≤ 1) :
    ∃ z : V → ℝ, (∀ v, |z v| = 0 ∨ |z v| = 1) ∧
      U.card ≤ 2 * (U.filter fun v => z v ≠ 0).card ∧
      ∀ i, |∑ v ∈ U, z v * A i v| ≤
        3 * √(U.card * (8 * log (2 * Fintype.card I / U.card))) := by
  classical
  let a := 8 * log (2 * Fintype.card I / U.card)
  obtain ⟨ha, he, budget⟩ := rate_budget (n := U.card) (m := Fintype.card I)
    (by positivity) (by exact_mod_cast hm)
  let t := √(a / U.card)
  have ha' : 0 < a := ha
  have ht : 0 < t := by unfold t; positivity
  have scale : (U.card : ℝ) * t^2 = a := by
    unfold t
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
  let code (x : Signs V) (i : I) := binIndex a (score U (fun v => t * A i v) x)
  have cheap (i : I) : ∑ x, a * |(code x i : ℝ)| ≤ Fintype.card (Signs V) * (2 * exp (-a)) := by
    apply cheap_index U ht.le ha' scale (fun v => t * A i v)
    intro v
    rw [abs_mul,abs_of_pos ht]
    exact mul_le_of_le_one_right ht.le (hA i v)
  obtain ⟨x,y,hc,hd⟩ := separated_pair U code hn he budget cheap
  refine ⟨fun i => (bit (x i) - bit (y i)) / 2,diff_bit x y, ?_,
    fun i => index_agree U (A i) x y ha' ht scale (congrFun hc i)⟩
  refine hd.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro i hi
  obtain ⟨hi,ne⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi, ?_⟩
  change (bit (x i) - bit (y i)) / 2 ≠ 0
  rw [opposite_bit ne]
  cases y i <;> norm_num [bit]

end ExpandersDiscrepancyAndTucker.Disc
