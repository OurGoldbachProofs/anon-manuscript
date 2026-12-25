import Mathlib.Tactic

/-! Uniform Newton interpolation on the geometric mesh.
The coefficient bounds depend on the dimension only. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

noncomputable section
open Finset
namespace CondensedDeep.Newton

def node (q : ℝ) (l i : ℕ) := q^i/q^l
def base (q : ℝ) (l k : ℕ) (z : ℝ) := ∏ i ∈ range k, (z-node q l i)
def weight (q : ℝ) (l k : ℕ) := ∏ i ∈ Ico k l, node q l i
def bound (l k : ℕ) := (((l:ℝ)+1)*2^l)^k

variable {q : ℝ} {l i k j : ℕ}

lemma node_pos (hq : 2 ≤ q) (l i : ℕ) : 0 < node q l i := by
  have : 0 < q := by linarith
  unfold node
  positivity

lemma node_mono (hq : 2 ≤ q) (l : ℕ) : Monotone (node q l) := by
  intro i j h
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by linarith) h)
    (pow_nonneg (by linarith) _)

lemma node_last (hq : 2 ≤ q) (l : ℕ) : node q l l = 1 := by
  have : 0 < q := by linarith
  exact div_self (by positivity)

lemma node_le (hq : 2 ≤ q) (hi : i ≤ l) : node q l i ≤ 1 :=
  (node_mono hq l hi).trans_eq (node_last hq l)

lemma separated (hq : 2 ≤ q) (l : ℕ) (hi : i < j) :
    node q l i ≤ node q l j / 2 := by
  have : 0 < q := by linarith
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  refine le_trans ?_ (node_mono hq l (show i+1 ≤ j from hi))
  unfold node
  rw [div_mul_eq_mul_div,pow_succ]
  gcongr

lemma weight_pos (hq : 2 ≤ q) (l k : ℕ) : 0 < weight q l k :=
  prod_pos fun i _ => node_pos hq l i

lemma weight_le (hq : 2 ≤ q) (l k : ℕ) : weight q l k ≤ 1 :=
  prod_le_one₀ (fun i _ => (node_pos hq l i).le) fun _ hi => node_le hq (mem_Ico.mp hi).2.le

lemma base_zero (q : ℝ) (l : ℕ) (hi : i < k) : base q l k (node q l i) = 0 :=
  prod_eq_zero (mem_range.mpr hi) (sub_self _)

lemma base_succ (q : ℝ) (l k : ℕ) (z : ℝ) :
    base q l (k+1) z = base q l k z * (z-node q l k) :=
  prod_range_succ _ _

lemma base_upper (hq : 2 ≤ q) (l : ℕ) (h : k ≤ i) :
    |base q l k (node q l i)| ≤ node q l i ^ k := by
  rw [base,abs_prod]
  have h' (j : ℕ) (hj : j ∈ range k) : |node q l i - node q l j| ≤ node q l i := by
    rw [abs_of_nonneg (sub_nonneg.mpr (node_mono hq l ((mem_range.mp hj).le.trans h)))]
    exact sub_le_self _ (node_pos hq l j).le
  simpa only [prod_const,card_range] using
    prod_le_prod₀ (s := range k) (fun j _ => abs_nonneg (node q l i - node q l j)) h'

lemma base_lower (hq : 2 ≤ q) (l k : ℕ) :
    (node q l k / 2) ^ k ≤ base q l k (node q l k) := by
  have h₁ : 0 < node q l k := node_pos hq l k
  have h₂ (j : ℕ) (hj : j ∈ range k) :
      node q l k / 2 ≤ node q l k - node q l j := by
    linarith only [separated hq l (mem_range.mp hj)]
  simpa only [base,prod_const,card_range] using
    prod_le_prod₀ (s := range k) (fun _ _ => show 0 ≤ node q l k / 2 by positivity) h₂

lemma weight_lower (hq : 2 ≤ q) (hk : k ≤ l) :
    node q l k ^ l ≤ weight q l k * node q l k ^ k := by
  have h₁ := node_pos hq l k
  have ht : node q l k ^ (l-k) ≤ weight q l k := by
    simpa only [weight,prod_const,Nat.card_Ico] using
      prod_le_prod₀ (s := Ico k l) (fun _ _ => h₁.le)
        (fun _ hi => node_mono hq l (mem_Ico.mp hi).1)
  exact le_trans (le_of_eq (by rw [← pow_add,Nat.sub_add_cancel hk]))
    (mul_le_mul_of_nonneg_right ht (pow_nonneg h₁.le k))

lemma weight_step (hq : 2 ≤ q) (hj : j ≤ k) (hk : k ≤ l) :
    weight q l j * node q l k ^ j ≤ weight q l k * node q l k ^ k := by
  have h₁ := node_pos hq l k
  have ht : (∏ i ∈ Ico j k, node q l i) ≤ node q l k ^ (k-j) := by
    simpa only [prod_const,Nat.card_Ico] using
      prod_le_prod₀ (s := Ico j k) (fun i _ => (node_pos hq l i).le)
        (fun _ hi => node_mono hq l (mem_Ico.mp hi).2.le)
  rw [weight,← prod_Ico_consecutive _ hj hk,mul_comm _ (∏ i ∈ Ico k l, node q l i),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (weight_pos hq l k).le
  exact (mul_le_mul_of_nonneg_right ht (pow_nonneg h₁.le j)).trans_eq
    (by rw [← pow_add,Nat.sub_add_cancel hj])

lemma bound_one (l k : ℕ) : 1 ≤ bound l k := by
  apply one_le_pow₀
  exact one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by norm_num))

lemma bound_mono (l : ℕ) (h : i ≤ k) : bound l i ≤ bound l k :=
  pow_le_pow_right₀
    (one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by norm_num))) h

lemma pivot (hq : 2 ≤ q) (hk : k ≤ l) (f c : ℕ → ℝ)
    (hf : |f k| ≤ node q l k ^ l) (hc : ∀ j < k, |c j| ≤ bound l k * weight q l j) :
    |(f k - ∑ j ∈ range k, c j * base q l j (node q l k)) /
        base q l k (node q l k)| ≤ bound l (k+1) * weight q l k := by
  let z := node q l k
  have hz : 0 < z := node_pos hq l k
  have hw := weight_pos hq l k
  have hb := bound_one l k
  have hb₀ : 0 < bound l k := by linarith
  let M := weight q l k * z^k
  have hm : 0 ≤ M := by unfold M; positivity
  have ht (j : ℕ) (hj : j ∈ range k) :
      |c j * base q l j z| ≤ bound l k * M := by
    rw [abs_mul]
    apply (mul_le_mul (hc j (mem_range.mp hj)) (base_upper hq l (mem_range.mp hj).le)
      (abs_nonneg _) (mul_nonneg hb₀.le (weight_pos hq _ _).le)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (weight_step hq (mem_range.mp hj).le hk) hb₀.le
  have hsum := (abs_sum_le_sum_abs _ _).trans (sum_le_sum ht)
  rw [sum_const,card_range,nsmul_eq_mul] at hsum
  have hbase := base_lower hq l k
  have hpos := lt_of_lt_of_le (pow_pos (by positivity : 0 < z / 2) k) hbase
  rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
  refine (abs_sub _ _).trans ?_
  calc
    _ ≤ bound l k * M + (k:ℝ) * (bound l k * M) :=
      add_le_add ((hf.trans (weight_lower hq hk)).trans (le_mul_of_one_le_left hm hb)) hsum
    _ ≤ bound l k * M + (l:ℝ) * (bound l k * M) := by gcongr
    _ ≤ bound l (k+1) * weight q l k * (z/2)^k := by
      have h₂ : 2^k * (z/2)^k = z^k := by rw [← mul_pow]; congr 1; ring
      have he : bound l (k+1) = bound l k * ((l:ℝ)+1) * 2^l := by
        rw [bound,bound,pow_succ]; ring
      rw [he]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
          (by positivity : 0 ≤ bound l k * ((l:ℝ)+1))) hw.le) (by positivity))
      unfold M
      linear_combination -(bound l k * ((l:ℝ)+1)*weight q l k)*h₂
    _ ≤ _ := mul_le_mul_of_nonneg_left hbase
      (mul_nonneg (zero_le_one.trans (bound_one _ _)) hw.le)

theorem interpolate (hq : 2 ≤ q) (l : ℕ) (f : ℕ → ℝ)
    (hf : ∀ t ≤ l, |f t| ≤ node q l t ^ l) (k : ℕ) (hk : k ≤ l+1) :
    ∃ c : ℕ → ℝ, (∀ j < k, |c j| ≤ bound l k * weight q l j) ∧
      ∀ i < k, f i = ∑ j ∈ range k, c j * base q l j (node q l i) := by
  induction k with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨c,hc,he⟩ := ih (by omega)
    have hk' : k ≤ l := by omega
    let d := (f k - ∑ j ∈ range k, c j * base q l j (node q l k)) /
      base q l k (node q l k)
    let b (j : ℕ) := if j = k then d else c j
    refine ⟨b,?_,?_⟩
    · intro j hj
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with h|h
      · subst j
        simpa only [b,ite_true,d] using pivot hq hk' f c (hf k hk') hc
      simp only [b,ite_eq_right h.ne]
      exact (hc j h).trans (mul_le_mul_of_nonneg_right (bound_mono l (Nat.le_succ k))
        (weight_pos hq _ _).le)
    intro i hi
    rw [sum_range_succ]
    have aux : (∑ j ∈ range k, b j * base q l j (node q l i)) =
        ∑ j ∈ range k, c j * base q l j (node q l i) := by
      apply sum_congr rfl
      intro j hj
      simp [b,(mem_range.mp hj).ne]
    rw [aux,show b k = d by simp [b]]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with h|h
    · subst i
      have hp := node_pos hq l k
      have hb := lt_of_lt_of_le (pow_pos (by positivity : 0 < node q l k / 2) k)
        (base_lower hq l k)
      rw [show d = _ from rfl,div_mul_cancel₀ _ hb.ne']
      ring
    rw [base_zero q l h,mul_zero,add_zero,← he i h]

end CondensedDeep.Newton
