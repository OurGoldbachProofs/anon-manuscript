import CondensedDeepExt.C3Witness
import CondensedDeepExt.C3Obstruction

noncomputable section
open Finset CondensedDeep.Grass
namespace CondensedDeepExt.C3WitnessBound

open C3Witness C3Mobius C3RankLaw C3Obstruction

variable {q l m j d a : ℕ}

/-- Each rank drop pays for the change of the coefficient exponent and
a further power for each surplus ambient dimension. -/
lemma saving (hl : 31 ≤ l) (hj : j ≤ 31) (hd : d ≤ j) :
    exponent 31 j + (l-31)*(j-d) ≤ exponent 31 d + (l-d)*(j-d) := by
  have e : ((exponent 31 j:ℝ) + ((l-31:ℕ):ℝ)*((j-d:ℕ):ℝ)) ≤
      ((exponent 31 d:ℝ) + ((l-d:ℕ):ℝ)*((j-d:ℕ):ℝ)) := by
    unfold exponent
    rw [valuation hj,valuation (hd.trans hj),Nat.cast_sub hl,Nat.cast_sub hd,
      Nat.cast_sub (hd.trans (hj.trans hl)),Nat.cast_ofNat]
    have hp : 0 ≤ (j:ℝ)-d := sub_nonneg.mpr (by exact_mod_cast hd)
    linarith only [hp,sq_nonneg ((j:ℝ)-d)]
  exact_mod_cast e

lemma saving_pair (hl : 31 ≤ l) (hu : l ≤ 36)
    (hj : j ≤ 31) (hd : d ≤ j) (hm : m ≤ d) (ha : a ≤ (l-31)*(j-m)) :
    a + exponent 31 j ≤ exponent 31 m + (l-d)*(j-d) + (d-m)*(72-l-m) := by
  have h₁ := saving hl hj hd
  have h₂ := saving (show 31 ≤ 72-l by omega) (hd.trans hj) hm
  rw [mul_comm (72-l-m)] at h₂
  have h₃ := Nat.mul_le_mul_right (d-m) (show l-31 ≤ 72-l-31 by omega)
  rw [show j-m = j-d+(d-m) by omega,mul_add] at ha
  omega

def term (q l m j d : ℕ) :=
  μ q 31 j * (prob q l j d * prob q d (72-l) m)

lemma term_bound (hq : 11 ≤ q) (hl : 31 ≤ l) (hu : l ≤ 36)
    (hj : j ≤ 31) (ha : a ≤ (l-31)*(j-m)) (d : ℕ) :
    (q:ℝ)^a * |term q l m j d| ≤ 8*(q:ℝ)^(exponent 31 m) := by
  unfold term
  by_cases hd : d ≤ j
  swap
  · rw [prob_zero hq (Or.inr (lt_of_not_ge hd)),zero_mul,mul_zero,abs_zero,mul_zero]
    positivity
  by_cases hm : m ≤ d
  swap
  · rw [prob_zero hq (Or.inl (lt_of_not_ge hm)),mul_zero,mul_zero,abs_zero,mul_zero]
    positivity
  have hp : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq' := zero_lt_one.trans_le hp
  have h₁ := hd.trans (hj.trans hl)
  have h₂ : m ≤ 72-l := by omega
  rw [abs_mul,abs_mul,abs_of_nonneg (nonneg hq h₁ hd),abs_of_nonneg (nonneg hq hm h₂)]
  have hμ : |μ q 31 j| ≤ 2*(q:ℝ)^(exponent 31 j) := coeff_bound hq hj
  have h₃ := upper hq h₁ hd
  have h₄ := upper hq hm h₂
  have h₅ := nonneg hq hm h₂
  have h₆ := nonneg hq h₁ hd
  calc
    _ ≤ (q:ℝ)^a * (2*(q:ℝ)^(exponent 31 j) * (2/(q:ℝ)^((l-d)*(j-d)) *
      (2/(q:ℝ)^((d-m)*(72-l-m))))) := by gcongr
    _ = 8*(q:ℝ)^(a+exponent 31 j) /
      (q:ℝ)^((l-d)*(j-d)+(d-m)*(72-l-m)) := by
      rw [pow_add,pow_add]; ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity),mul_assoc,← pow_add,← add_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (saving_pair hl hu hj hd hm ha))
        (by norm_num)

lemma sum_bound (hq : 11 ≤ q) (hl : 31 ≤ l) (hu : l ≤ 36)
    (J : Finset ℕ) (hJ : J ⊆ range 32)
    (ha : ∀ j ∈ J, a ≤ (l-31)*(j-m)) :
    (q:ℝ)^a * |∑ j ∈ J, ∑ d ∈ range (l+1), term q l m j d| ≤
      (J.card:ℝ) * ((l+1:ℕ):ℝ) * (8*(q:ℝ)^exponent 31 m) := by
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ _j ∈ J, ∑ _d ∈ range (l+1), 8*(q:ℝ)^exponent 31 m := by
      refine sum_le_sum fun j hj => ?_
      refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
      rw [mul_sum]
      exact sum_le_sum fun d _ => term_bound hq hl hu
        (Nat.le_of_lt_succ (mem_range.mp (hJ hj))) (ha j hj) d
    _ = _ := by rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_range,mul_assoc]

lemma z_expand (q l t : ℕ) :
    z q l t = ∑ j ∈ range 32, ∑ d ∈ range (l+1), term q l (l-t) j d := by
  simp only [z,mul_sum,term]

lemma leading_term (hq : 11 ≤ q) : (∑ d ∈ range 37, term q 36 0 0 d) = 1 := by
  rw [sum_eq_single_of_mem 0 (by decide) (by
    intro d _ hd
    rw [term,prob_zero hq (Or.inr (Nat.pos_of_ne_zero hd)),zero_mul,mul_zero])]
  simp [term,mu_zero,prob,framePrice]

theorem positive (hq : 11 ≤ q) : 1/4 ≤ z q 36 36 := by
  let J := (range 32).erase 0
  let u := ∑ j ∈ J, ∑ d ∈ range 37, term q 36 0 j d
  have ha (j) (hj : j ∈ J) : 5 ≤ (36-31)*(j-0) := by
    have := (mem_erase.mp hj).1
    omega
  have hh := sum_bound hq (by decide : 31 ≤ 36) le_rfl J (erase_subset _ _) ha
  have he : J.card = 31 := by rw [show J = _ from rfl, card_erase_of_mem (by decide),card_range]
  rw [he] at hh
  change (q:ℝ)^5 * |u| ≤ _ at hh
  norm_num [exponent] at hh
  have hm : (11:ℝ)^5 ≤ (q:ℝ)^5 :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq) _
  have ht : |u| ≤ 1/2 := by
    linarith only [(mul_le_mul_of_nonneg_right hm (abs_nonneg u)).trans hh]
  rw [z_expand, ← add_sum_erase _ _ (by decide : 0 ∈ range 32)]
  change 1/4 ≤ (∑ d ∈ range 37, term q 36 0 0 d) + u
  rw [leading_term hq]
  linarith only [(abs_le.mp ht).1]

lemma outside (hq : 11 ≤ q) (hm : 31 < m) (j : ℕ) (hj : j ≤ 31) (d : ℕ) :
    term q l m j d = 0 := by
  unfold term
  by_cases h : j < d
  · rw [prob_zero hq (Or.inr h), zero_mul,mul_zero]
  · rw [prob_zero hq (Or.inl (show d < m by omega)), mul_zero,mul_zero]

theorem bounds (hq : 11 ≤ q) : Bounds q (z q) := by
  refine ⟨positive hq,fun l hl t _ => ?_⟩
  split
  · next h =>
    rcases h with h|h
    · exact z_zero hq h t
    · rw [z_expand]
      exact sum_eq_zero fun j hj => sum_eq_zero fun d _ =>
        outside hq h j (Nat.le_of_lt_succ (mem_range.mp hj)) d
  · rw [z_expand]
    have hh := sum_bound (a := 0) (m := l-t) hq (by omega) hl (range 32)
      (Subset.refl _) (fun _ _ => Nat.zero_le _)
    rw [pow_zero,one_mul,card_range] at hh
    refine hh.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 32*(l+1)*8 ≤ 1000000 by omega)) (by positivity)

end CondensedDeepExt.C3WitnessBound
