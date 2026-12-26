import CondensedFrontier.JointRectangle

/-! A rectangular rank moment, with independent dimensions on the two sides.
The smaller dimension is used first in the rank law. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace CondensedFrontier.Rectangular
open Finset CondensedDeepExt.C3Mobius CondensedDeepExt.C3RankLaw
open CondensedDeepExt.C3Witness

def sample (q l y m j : ℕ) : ℝ :=
  ∑ d ∈ range (l+1), prob q l j d * prob q d y m

def functional (q k : ℕ) (f : ℕ → ℝ) : ℝ := ∑ j ∈ range (k+1), μ q k j * f j

def factor (k l : ℕ) : ℝ := ((k:ℝ)+1)*((l:ℝ)+1)*8

variable {q l y k j d m : ℕ}

lemma difference (hj : j ≤ k) (hd : d ≤ j) (hm : m ≤ d)
    (hl : k ≤ l) (hy : k ≤ y) :
    j-m + exponent k j ≤ exponent k m + ((l-d)*(j-d)+(y-m)*(d-m)) := by
  have h₁ := hd.trans hj
  have h₂ := hm.trans h₁
  have hs (u v : ℕ) (h : v ≤ u) : 0 ≤ ((u:ℝ)-v)*((u:ℝ)-v-1) := by
    rcases h.eq_or_lt with e|e
    · rw [e,sub_self,zero_mul]
    · have hu : (v:ℝ)+1 ≤ u := by exact_mod_cast e
      exact mul_nonneg (by linarith only [hu]) (by linarith only [hu])
  have hi : ((j-m : ℕ):ℝ) + exponent k j ≤ (exponent k m:ℝ) +
      (((l-d)*(j-d)+(y-m)*(d-m):ℕ):ℝ) := by
    rw [exponent_real hj,exponent_real h₂]
    push_cast [hm.trans hd,h₁.trans hl,hd,h₂.trans hy,hm]
    have ht (u v : ℕ) (h : v ≤ u) : 0 ≤ (u:ℝ)-v := sub_nonneg.mpr (by exact_mod_cast h)
    linarith only [hs j d hd,hs d m hm,
      mul_nonneg (ht l k hl) (ht j d hd),mul_nonneg (ht y k hy) (ht d m hm)]
  exact_mod_cast hi

lemma weighted (hq : 11 ≤ q) (hj : j ≤ k) (hl : k ≤ l) (hy : k ≤ y)
    {a : ℕ} (ha : a ≤ j-m) (d : ℕ) :
    (q:ℝ)^a * |μ q k j * (prob q l j d * prob q d y m)| ≤ 8*(q:ℝ)^exponent k m := by
  have hp : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hp' := zero_lt_one.trans_le hp
  by_cases hd : d ≤ j
  swap
  · rw [prob_zero hq (Or.inr (lt_of_not_ge hd)),zero_mul,mul_zero,abs_zero,mul_zero]
    positivity
  by_cases hm : m ≤ d
  swap
  · rw [prob_zero (m := d) hq (Or.inl (lt_of_not_ge hm)),mul_zero,mul_zero,abs_zero,mul_zero]
    positivity
  have hd' := hd.trans (hj.trans hl)
  have hm' := hm.trans (hd.trans (hj.trans hy))
  have h₁ := nonneg hq hd' hd
  have h₂ := nonneg hq hm hm'
  have hg := (Nat.add_le_add_right ha _).trans (difference hj hd hm hl hy)
  rw [abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg h₂]
  have hc : |μ q k j| ≤ 2*(q:ℝ)^exponent k j := coeff_bound hq hj
  have h₃ := upper hq hd' hd
  have h₄ := upper hq hm hm'
  calc
    _ ≤ (q:ℝ)^a * (2*(q:ℝ)^exponent k j *
        (2/(q:ℝ)^((l-d)*(j-d)) * (2/(q:ℝ)^((y-m)*(d-m))))) := by
      rw [Nat.mul_comm (y-m) (d-m)]
      gcongr
    _ = 8*(q:ℝ)^(a+exponent k j) / (q:ℝ)^((l-d)*(j-d)+(y-m)*(d-m)) := by
      rw [pow_add,pow_add]
      ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity),mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp hg) (by norm_num)

lemma sum_bound (hq : 11 ≤ q) (hl : k ≤ l) (hy : k ≤ y)
    (J : Finset ℕ) (hJ : J ⊆ range (k+1)) {a : ℕ} (ha : ∀ j ∈ J, a ≤ j-m) :
    (q:ℝ)^a * |∑ j ∈ J, μ q k j * sample q l y m j| ≤ factor k l * (q:ℝ)^exponent k m := by
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ _j ∈ J, ∑ _d ∈ range (l+1), 8 * (q:ℝ)^exponent k m := by
      refine sum_le_sum fun j hj => ?_
      rw [sample,mul_sum]
      refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
      rw [mul_sum]
      exact sum_le_sum fun d _ => weighted hq (Nat.le_of_lt_succ (mem_range.mp (hJ hj)))
        hl hy (ha j hj) d
    _ ≤ _ := by
      have he : (J.card:ℝ) ≤ k+1 := by
        exact_mod_cast ((card_le_card hJ).trans_eq (card_range _))
      simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,factor,mul_assoc]
      gcongr

theorem support (hq : 11 ≤ q) (hly : l ≤ y) :
    functional q k (sample q l y m) = 0 ∨
      (k ≤ l ∧ m ≤ k ∧ |functional q k (sample q l y m)| ≤ factor k l * (q:ℝ)^exponent k m) := by
  by_cases hl : l < k
  · exact Or.inl (mixture_zero hq hl (fun d => prob q d y m))
  by_cases hm : k < m
  · left
    refine sum_eq_zero fun j hj => ?_
    rw [sample]
    have hj' := mem_range.mp hj
    rw [sum_eq_zero (fun d _ => ?_),mul_zero]
    by_cases hd : d ≤ j
    · rw [prob_zero (m := d) (n := y) hq (Or.inl (show d < m by omega)),mul_zero]
    · rw [prob_zero hq (Or.inr (lt_of_not_ge hd)),zero_mul]
  have hl' := le_of_not_gt hl
  refine Or.inr ⟨hl', le_of_not_gt hm, ?_⟩
  have h := sum_bound (m := m) hq hl' (hl'.trans hly) _ (Subset.refl _)
    (fun j _ => Nat.zero_le (j-m))
  simpa only [pow_zero,one_mul,functional] using h

lemma at_zero (hq : 11 ≤ q) (l y : ℕ) : sample q l y 0 0 = 1 := by
  rw [sample,sum_eq_single_of_mem 0 (mem_range.mpr (by omega)) (fun d _ hd => by
    rw [prob_zero hq (Or.inr (Nat.pos_of_ne_zero hd)),zero_mul])]
  simp [prob,CondensedDeep.Grass.framePrice]

theorem detects (hq : 11 ≤ q) (hl : k ≤ l) (hy : k ≤ y) (hb : 2 * factor k l ≤ q) :
    1/2 ≤ functional q k (sample q l y 0) := by
  let J := (range (k+1)).erase 0
  let r := ∑ j ∈ J, μ q k j * sample q l y 0 j
  have h := sum_bound (m := 0) (a := 1) hq hl hy J (erase_subset _ _) (fun j hj => by
    have := (mem_erase.mp hj).1
    omega)
  change (q:ℝ)^1 * |r| ≤ _ at h
  simp only [pow_one,exponent,Nat.zero_mul,Nat.zero_div,Nat.sub_zero,pow_zero,mul_one] at h
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hr : |r| ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h,hb]
  rw [functional,← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < k+1)),mu_zero,at_zero hq]
  change 1/2 ≤ 1 * 1 + r
  linarith only [(abs_le.mp hr).1]

end CondensedFrontier.Rectangular
