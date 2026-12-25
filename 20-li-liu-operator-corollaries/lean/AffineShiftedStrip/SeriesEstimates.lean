import AffineShiftedStrip.LocalPrimes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AffineShiftedStrip
open Finset

namespace Singular
open PowerSeries
open scoped Classical

variable {ι : Type*}

theorem coefficient_budget (s : Finset ι) (j : ι → ℕ) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (r n : ℕ) (hn : n ≤ r) :
    let E := ∏ i ∈ s, (1 + C (a i) * X^(j i))
    0 ≤ coeff n (E * geom 1) ∧
    coeff n (E * geom 1) ≤ ∏ i ∈ s, if j i ≤ r then 1+a i else 1 := by
  induction s using Finset.induction_on generalizing n with
  | empty => simp [geom]
  | @insert i t hit ih =>
    have hp := ha i (mem_insert_self _ _)
    have ht (k : ι) (hk : k ∈ t) := ha k (mem_insert_of_mem hk)
    let E := ∏ i ∈ t, (1 + C (a i) * X^(j i))
    let L := ∏ i ∈ t, if j i ≤ r then 1+a i else 1
    obtain ⟨hl,he⟩ : 0 ≤ coeff n (E * geom 1) ∧ coeff n (E * geom 1) ≤ L := ih ht n hn
    have hL : 0 ≤ L := hl.trans he
    dsimp only
    rw [prod_insert hit,prod_insert hit]
    change 0 ≤ coeff n ((1 + C (a i) * X^(j i))*E * geom 1) ∧
      coeff n ((1 + C (a i)*X^(j i))*E * geom 1) ≤ _ * L
    simp only [mul_assoc, add_mul,one_mul, map_add,coeff_C_mul,coeff_X_pow_mul']
    by_cases hji : j i ≤ n
    · obtain ⟨hl',he'⟩ : 0 ≤ coeff (n-j i) (E * geom 1) ∧ coeff (n-j i) (E * geom 1) ≤ L :=
        ih ht (n-j i) (by omega)
      simp only [ite_eq_left hji,ite_eq_left (hji.trans hn),add_mul,one_mul]
      exact ⟨add_nonneg hl (mul_nonneg hp hl'),
        add_le_add he (mul_le_mul_of_nonneg_left he' hp)⟩
    · simp only [ite_eq_right hji,mul_zero,add_zero]
      refine ⟨hl, he.trans (le_mul_of_one_le_left hL ?_)⟩
      split <;> linarith

variable {q : ℕ} {j : ι → ℕ} {h : ι → Prop}

def sizes (q : ℕ) (j : ι → ℕ) (i : ι) : ℝ := (q:ℝ)^j i

theorem sizes_ge (hq : 2 ≤ q) (hj : ∀ i, 1 ≤ j i) (i : ι) : 2 ≤ sizes q j i := by
  unfold sizes
  exact_mod_cast hq.trans (Nat.le_self_pow (Nat.ne_of_gt (hj i) : j i ≠ 0) q)

theorem sizes_three (hq : 2 ≤ q) (hj : ∀ i, 1 ≤ j i)
    (i : ι) (hi : sizes q j i ≠ 2) : 3 ≤ sizes q j i := by
  have hq' := sizes_ge hq hj i
  unfold sizes at *
  have hne : q^j i ≠ 2 := by exact_mod_cast hi
  have hge : 2 ≤ q^j i := by exact_mod_cast hq'
  exact_mod_cast (by omega : 3 ≤ q^j i)

theorem coefficient_unit (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (r : ℕ) :
    1 ≤ coeff r ((∏ i ∈ s, (1 + C (a i) * X^(j i))) * geom 1) := by
  induction s using Finset.induction_on generalizing r with
  | empty => simp [geom]
  | @insert i t hit ih =>
    have ht (k : ι) (hk : k ∈ t) := ha k (mem_insert_of_mem hk)
    have hp := ha i (mem_insert_self _ _)
    rw [prod_insert hit]
    simp only [mul_assoc,add_mul,one_mul,map_add,coeff_C_mul,coeff_X_pow_mul']
    apply (ih ht r).trans
    apply le_add_of_nonneg_right
    refine mul_nonneg hp ?_
    split
    · exact zero_le_one.trans (ih ht _)
    · exact le_rfl

variable [Fintype ι]

theorem B_pos (hq : 2 ≤ q) (hj : ∀ i, 1 ≤ j i) (h : ι → Prop) :
    0 < B (sizes q j) h := by
  unfold B
  have hc := constant_pos _ (sizes_ge hq hj)
  have hp (i : ι) (_ : i ∈ univ) : 0 < correction (sizes q j i) (h i) :=
    lt_of_lt_of_le zero_lt_one (correction_ge (sizes_ge hq hj i) _)
  exact mul_pos (mul_pos (by positivity) hc) (prod_pos hp)

theorem B_log (hq : 2 ≤ q) (hj : ∀ i, 1 ≤ j i) (hs : CountBound q j univ)
    (ht : (twos (sizes q j)).card ≤ 2) {d : ℕ} (hd : (univ.filter h).card ≤ d) :
    B (sizes q j) h ≤ 16 * Real.exp 16 * Real.log (d+2) := by
  let s := univ.filter fun i => sizes q j i ≠ 2 ∧ h i
  have hs' : CountBound q j s := subset_count hs (subset_univ s)
  have hc : s.card ≤ d := (card_le_card
    (show s ⊆ univ.filter h from fun i hi =>
      mem_filter.mpr ⟨mem_univ i,(mem_filter.mp hi).2.2⟩)).trans hd
  have hprod := split_bound hq hs' (fun i _ => hj i)
    (fun i hi => sizes_three hq hj i (mem_filter.mp hi).2.1) hc
  have e : (∏ i, correction (sizes q j i) (h i)) = ∏ i ∈ s, (1+cost ((q:ℝ)^j i)) := by
    unfold s
    rw [prod_filter]
    apply prod_congr rfl
    intro i _
    by_cases hi : sizes q j i = 2
    · simp [correction,hi]
    by_cases hh : h i
    · have hp := sizes_three hq hj i hi
      have hne : sizes q j i - 2 ≠ 0 := by linarith
      simp only [correction,hh,ite_true,ne_eq,hi,and_true,ite_false,not_false_eq_true,
        cost,show (q:ℝ)^j i = sizes q j i from rfl]
      field_simp
      ring
    · simp [correction,hh,hi]
  have hcp : primeConstant (sizes q j) ≤ 1 := by
    unfold primeConstant
    apply prod_le_one₀
    · intro i _
      split
      · norm_num
      · exact (base_range (sizes_ge hq hj i)).1
    · intro i _
      split
      · exact le_rfl
      · exact (base_range (sizes_ge hq hj i)).2
  have hb : (2:ℝ)^(twos (sizes q j)).card * primeConstant (sizes q j) ≤ 4 := by
    refine (mul_le_of_le_one_right (by positivity) hcp).trans ?_
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht).trans_eq (by norm_num)
  rw [B, e]
  have hs0 : 0 ≤ ∏ i ∈ s, (1 + cost ((q:ℝ)^j i)) :=
    prod_nonneg fun i hi => add_nonneg zero_le_one
      (cost_nonneg (sizes_three hq hj i (mem_filter.mp hi).2.1))
  exact (mul_le_mul hb hprod hs0 (by norm_num)).trans_eq (by ring)

theorem kappa_linear (hq : 2 ≤ q) (hj : ∀ i, 1 ≤ j i)
    (ht : ∀ i, sizes q j i = 2 → j i = 1) (hs : CountBound q j univ)
    (h : ι → Prop) (r : ℕ) :
    |kappa q (masses q (sizes q j) j h (fun _ => False)) r| ≤
      B (sizes q j) h * Real.exp 13 * (r+1) := by
  let Q := sizes q j
  let s := univ.filter fun i => Q i ≠ 2 ∧ ¬h i
  let t := s.filter fun i => j i ≤ r
  have hp (i : ι) (hi : i ∈ s) : 3 ≤ Q i :=
    sizes_three hq hj i (mem_filter.mp hi).2.1
  have ht' (i : ι) (hi : i ∈ t) : 3 ≤ (q:ℝ)^j i := hp i (mem_filter.mp hi).1
  have he := small_cost hq (subset_count hs (subset_univ t))
    (u := r+1) (fun i hi => mem_Icc.mpr ⟨hj i,(mem_filter.mp hi).2.trans (Nat.le_succ _)⟩) ht'
  have hprod := product_cost ht' (Nat.succ_pos r) he
  rw [Nat.cast_succ] at hprod
  have hb := B_pos hq hj h
  rw [F_series _ _ (sizes_ge hq hj) _ ht,kappa_explicit]
  split
  · let m := r - missing Q h
    have hsum := coefficient_budget s j (fun i => cost (Q i))
      (fun i hi => cost_nonneg (hp i hi)) r m (Nat.sub_le _ _)
    dsimp only at hsum
    rw [geom_total,← prod_filter] at hsum
    change 0 ≤ ∑ i ∈ range (m+1), coeff i (extra Q j h) ∧
      ∑ i ∈ range (m+1), coeff i (extra Q j h) ≤ ∏ i ∈ t, (1 + cost ((q:ℝ)^j i)) at hsum
    rw [abs_of_nonneg (mul_nonneg hb.le hsum.1),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsum.2.trans hprod) hb.le
  · rw [abs_zero]
    positivity

theorem kappa_positive (hq : 2 ≤ q) (hj : ∀ i, 1 ≤ j i)
    (ht : ∀ i, sizes q j i = 2 → j i = 1) (h : ι → Prop) (r : ℕ)
    (hr : missing (sizes q j) h ≤ r) :
    B (sizes q j) h ≤ kappa q (masses q (sizes q j) j h (fun _ => False)) r := by
  rw [F_series _ _ (sizes_ge hq hj) _ ht,kappa_explicit,ite_eq_left hr,← geom_total]
  refine le_mul_of_one_le_right (B_pos hq hj h).le ?_
  apply coefficient_unit
  intro i hi
  exact cost_nonneg (sizes_three hq hj i (mem_filter.mp hi).2.1)

end Singular
end AffineShiftedStrip
