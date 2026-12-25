import CondensedDeep.IdentityFlags

/-! Common denominator identities for the two orientations of a flag transfer. -/

noncomputable section
open Finset CondensedDeep.Grass CondensedDeep.Newton
namespace CondensedDeepExt.C3Change

def block (x : ℝ) (t k : ℕ) := ∏ i ∈ range k, (1-x^(t-i))

def phi (x : ℝ) (n : ℕ) := block x n n

variable {q n l k t j : ℕ}

theorem phi_lower (hq : 11 ≤ q) (n : ℕ) : 1 ≤ (2:ℝ)^n * phi (q:ℝ)⁻¹ n := by
  have hq₂ : 2 ≤ (q:ℝ) := by exact_mod_cast (show 2 ≤ q by omega)
  have hq₀ : 0 < (q:ℝ) := by linarith
  have h := (inv_le_inv₀ hq₀ (by norm_num : (0:ℝ) < 2)).mpr hq₂
  rw [phi,block,show (2:ℝ)^n = ∏ _ ∈ range n, (2:ℝ) by simp,← prod_mul_distrib]
  refine le_trans (b := ∏ _ ∈ range n, (1:ℝ)) (by simp) ?_
  apply prod_le_prod₀ (fun _ _ => zero_le_one)
  intro i hi
  have hi' : 1 ≤ n-i := by have := mem_range.mp hi; omega
  have hh := pow_le_pow_of_le_one (by positivity : 0 ≤ (q:ℝ)⁻¹)
    (show (q:ℝ)⁻¹ ≤ 1 by linarith) hi'
  rw [pow_one] at hh
  linarith

lemma phi_pos (hq : 11 ≤ q) (n : ℕ) : 0 < phi (q:ℝ)⁻¹ n :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (phi_lower hq n)) (by positivity)

lemma phi_split (x : ℝ) (hk : k ≤ n) :
    phi x n = block x n k * phi x (n-k) := by
  unfold phi block
  conv_lhs => arg 1; rw [← Nat.add_sub_of_le hk]
  rw [prod_range_add]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [Nat.sub_sub]

lemma one_factor (hq : 11 ≤ q) {i : ℕ} (hi : i < t) (ht : t ≤ l) :
    (1-(q:ℝ)⁻¹^(l-i)) * (((q:ℝ)^t-q^i)/((q:ℝ)^l-q^i)) =
      (q:ℝ)⁻¹^(l-t) * (1-(q:ℝ)⁻¹^(t-i)) := by
  have hq₁ : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hp : 0 < (q:ℝ) := by linarith
  have hd := (sub_pos.mpr (pow_lt_pow_right₀ hq₁ (hi.trans_le ht))).ne'
  rw [inv_pow,inv_pow,inv_pow,pow_sub₀ _ hp.ne' (hi.trans_le ht).le,
    pow_sub₀ _ hp.ne' ht,pow_sub₀ _ hp.ne' hi.le]
  field_simp

lemma normalized (hq : 11 ≤ q) (ht : t ≤ l) :
    phi (q:ℝ)⁻¹ l * flag q l k t =
      if k ≤ t then (q:ℝ)⁻¹^(k*(l-t)) * block (q:ℝ)⁻¹ t k * phi (q:ℝ)⁻¹ (l-k)
      else 0 := by
  split
  next hk =>
    have hq₂ : 2 ≤ (q:ℝ) := by exact_mod_cast (show 2 ≤ q by omega)
    rw [phi_split _ (hk.trans ht),mul_right_comm, flag_formula hq₂]
    congr 1
    unfold block
    rw [← prod_mul_distrib,mul_comm k (l-t),pow_mul,
      show ((q:ℝ)⁻¹^(l-t))^k = ∏ _ ∈ range k, (q:ℝ)⁻¹^(l-t) by simp,
      ← prod_mul_distrib]
    exact prod_congr rfl fun _ hi => one_factor hq ((mem_range.mp hi).trans_le hk) ht
  next hk =>
    rw [flag,base_zero _ _ (lt_of_not_ge hk),zero_div,mul_zero]

theorem low (hq : 11 ≤ q) (_hl : l ≤ 36) (ht : t ≤ l) (_hk : k < l) :
    phi (q:ℝ)⁻¹ l * flag q l k t =
      if k ≤ t then (q:ℝ)⁻¹^(k*(l-t)) * block (q:ℝ)⁻¹ t k * phi (q:ℝ)⁻¹ (l-k)
      else 0 :=
  normalized hq ht

lemma dual (hq : 11 ≤ q) (hk : k ≤ n) (ht : t ≤ n) :
    flag q n k t = flag q n (n-t) (n-k) := by
  apply mul_left_cancel₀ (phi_pos hq n).ne'
  rw [normalized hq ht,normalized hq (Nat.sub_le n k)]
  by_cases h : k ≤ t
  · have hs : n-t ≤ n-k := by omega
    rw [ite_eq_left h,ite_eq_left hs,Nat.sub_sub_self hk,Nat.sub_sub_self ht,
      mul_comm (n-t) k]
    apply mul_right_cancel₀ (phi_pos hq (t-k)).ne'
    have he := phi_split (q:ℝ)⁻¹ hs
    rw [show n-k-(n-t) = t-k by omega] at he
    rw [he,phi_split (q:ℝ)⁻¹ h]
    ring
  rw [ite_eq_right h,ite_eq_right (by omega : ¬ n-t ≤ n-k)]

theorem high (hq : 11 ≤ q) (hl : l ≤ 36) (ht : t ≤ l) (hj : l < j) (hj' : j ≤ 36) :
    phi (q:ℝ)⁻¹ (72-l) * (flag q 72 (2*l-t) j / flag q 72 l j) =
      if 2*l ≤ j+t then
        (q:ℝ)⁻¹^((72-j)*(l-t)) * block (q:ℝ)⁻¹ (72-2*l+t) (72-j) * phi (q:ℝ)⁻¹ (j-l)
      else 0 := by
  have hq₃ : 3 ≤ q := by omega
  have hq₂ : 2 ≤ (q:ℝ) := by exact_mod_cast (show 2 ≤ q by omega)
  have hk : 72-j ≤ 72-l := by omega
  have hn : 72-l ≤ 72 := by omega
  have hp := flag_positive hq₂ hk hn
  have he : flag q 72 (2*l-t) j / flag q 72 l j = flag q (72-l) (72-j) (72-2*l+t) := by
    rw [dual hq (by omega : 2*l-t ≤ 72) (by omega : j ≤ 72),
      dual hq (by omega : l ≤ 72) (by omega : j ≤ 72), div_eq_iff hp.ne',
      flag_chain hq₃ hk hn,show 72-(2*l-t) = 72-2*l+t by omega]
  rw [he,normalized hq (by omega : 72-2*l+t ≤ 72-l),
    show 72-l-(72-2*l+t) = l-t by omega, show 72-l-(72-j) = j-l by omega]
  simp only [show 72-j ≤ 72-2*l+t ↔ 2*l ≤ j+t by omega]

end CondensedDeepExt.C3Change
